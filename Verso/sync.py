"""Build native Verso guides and runnable source editions from the pinned Git blobs."""
from pathlib import Path
import argparse, hashlib, json, re, subprocess, urllib.parse
from collections import defaultdict

here = Path(__file__).resolve().parent
args = argparse.ArgumentParser(description=__doc__)
args.add_argument('--check',action='store_true',help='Reject stale tracked guides.')
args.add_argument('--cache',type=Path,help='Optional numbered snapshot cache, validated against Git.')
args.add_argument('--out',type=Path,default=here/'Legacy')
opts = args.parse_args()
manifest = json.loads((here/'snapshot.json').read_text(encoding='utf8'))
volumes = iter(line.split('|') for line in (here/'volumes.txt').read_text(encoding='utf8').splitlines())
groups, folders = defaultdict(list), {}
names = {}
roman = {x:i+1 for i,x in enumerate('I II III IV V VI'.split())}
def order(o):
    n,path,_,_ = o
    unit = path.split('/')[2]
    if 'Geometry:' in path:
        m = re.search(r'Section(\d+)',path)
        if m: return int(m[1]),path
    head = re.match(r'^(\d+|[IVX]+)[. _]',unit)
    return (roman.get(head[1],0) or int(head[1])) if head else 0,path
def save(p,content,check=False):
    if check and opts.check:
        if p.read_bytes()!=content.encode():raise SystemExit(f'Stale guide {p}')
        return
    p.parent.mkdir(exist_ok=True,parents=True)
    p.write_bytes(content.encode('utf8'))
for row in manifest['files']:
    n,path,sha = row['n'],row['path'],row['sha']
    folder='/'.join(path.split('/')[:2])
    if folder not in folders:folders[folder]=tuple(next(volumes))
    if opts.cache:
        raw=(opts.cache/f'{n}.lean').read_bytes()
    else:
        raw=subprocess.check_output(['git','show',manifest['revision']+':'+path],cwd=here)
    assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==sha,path
    src=raw.decode('utf-8-sig')
    entries=re.findall(r"(?m)^(?:(?:noncomputable|protected|private|public) )*(?:def|abbrev|theorem|lemma|structure|class|inductive) ([\w.']+)",src)
    groups[folders[folder]].append((n,path,src,entries))
    names[n]=f'Legacy.{folders[folder][0]}.Unit{n:03}'
assert next(volumes,None) is None
imports = {'calculus.Chapter13':209,'SS08RiemannMapping':250,'AnalyticTripleProduct':253}
# The fixed snapshot spans several Mathlib versions. Adapt these proof
# terms to 4.28 without changing their declarations or source blobs.
ports = {
    378: [
        ('h.hcomp (Homotopic.refl _)', '(Homotopic.refl e.invFun).comp h'),
        ('(Homotopic.refl _).hcomp h', 'h.comp (Homotopic.refl e.invFun)'),
        ('(Homotopic.refl g).hcomp hl', 'hl.comp (Homotopic.refl g)'),
        ('hr.hcomp (Homotopic.refl h)', '(Homotopic.refl h).comp hr'),
        ('(Homotopic.refl f).hcomp hgh', 'hgh.comp (Homotopic.refl f)'),
    ],
    379: [('Aut.autMulEquivOfIso (asIso k)', '((Groupoid.isoEquivHom ..).symm k).conj')],
}
tick=chr(96)
index=['# The collection','', 'Each English guide opens the pinned Lean sources in reading order. Run '+tick+'python3 sync.py'+tick+' to generate the corresponding literate modules under '+tick+'Legacy/'+tick+'.','']
for (key,title,guide),units in groups.items():
    header='set_option doc.verso true\n\n/-!\n# '+title+'\n\n'+guide+'\n\n'
    book=[header+'Each link opens the original source at the recorded revision. The names below are reading landmarks. Source inclusion does not certify successful compilation.']
    index.append(f'- [{title}](Collection/{key}.lean) · {len(units)} files')
    for j,(n,path,src,entries) in enumerate(sorted(units,key=order),1):
        url='https://github.com/AItoBit/mathematics/blob/'+manifest['revision']+'/'+urllib.parse.quote(path)
        # Identify anchor declarations directly, so changing a source changes the guide.
        examples=list(dict.fromkeys(entries[:2]+entries[-1:]))
        detail='Read '+' then '.join('{lit}'+tick+e+tick for e in examples)+'.' if examples else 'Inspect the definitions and the local examples.'
        unit=f'## Unit {j}\n\n[Lean source]({url}) · '+'{lit}'+tick+names[n]+tick+'\n\n'+detail
        book.append(unit)
        # Retain introductory Markdown as ordinary comments. Declaration docstrings
        # stay in their original mode, preserving all commands and tactic scripts.
        src=src.replace('/-!', '/- ')
        for old,new in ports.get(n, []):
            if src.count(old) != 1:raise ValueError(f'Updated proof needs review in {path}')
            src=src.replace(old,new)
        for old,k in imports.items():
            src=re.sub(r'(?m)^import '+re.escape(old)+r'$', 'import '+names[k],src)
        end=max([m.end() for m in re.finditer(r'(?m)^(?:(?:public|meta|private) )*import [^\n]+',src)]+[0])
        body=src[:end]+'\n\n'+header+unit+'\n-/\n\nset_option doc.verso false\n'+src[end:]
        save(opts.out/key/f'Unit{n:03}.lean',body)
    save(here/'Collection'/f'{key}.lean','\n\n'.join(book)+'\n-/\n',True)
save(here/'COLLECTION.md','\n'.join(index)+'\n',True)
print(len(groups),'guides and',len(names),'source units from',manifest['revision'])
