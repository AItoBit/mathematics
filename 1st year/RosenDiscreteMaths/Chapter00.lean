/-!
# Rosen, Discrete Mathematics and Its Applications (8th edition)
## Preliminaries

This module encodes the section classification in the preface and the numbered
exercise cross-references in “To the Student.” The mathematical development
starts in Chapter 1.
-/

namespace Rosen.DiscreteMaths.Preliminaries

/-- The three columns of the suggested-coverage table in the preface. -/
structure ChapterCoverage where
  core : List Nat
  optionalCS : List Nat
  optionalMath : List Nat
  deriving Repr

/-- The chapter number is the list index plus one. Entries are section numbers
within that chapter. The table gives suggested coverage. -/
def coverage : List ChapterCoverage :=
  [⟨[1, 2, 3, 4, 5, 6, 7, 8], [], []⟩,
   ⟨[1, 2, 3, 4, 6], [], [5]⟩,
   ⟨[], [1, 2, 3], []⟩,
   ⟨[1, 2, 3, 4], [5, 6], []⟩,
   ⟨[1, 2, 3], [4, 5], []⟩,
   ⟨[1, 2, 3], [6], [4, 5]⟩,
   ⟨[1], [4], [2, 3]⟩,
   ⟨[1, 5], [3], [2, 4, 6]⟩,
   ⟨[1, 3, 5], [2], [4, 6]⟩,
   ⟨[1, 2, 3, 4, 5], [], [6, 7, 8]⟩,
   ⟨[1], [2, 3], [4, 5]⟩,
   ⟨[], [1, 2, 3, 4], []⟩,
   ⟨[], [1, 2, 3, 4, 5], []⟩]

/-- Section counts from the table of contents, in chapter order. -/
def sectionCounts : List Nat := [8, 6, 3, 6, 5, 6, 4, 6, 6, 8, 5, 4, 5]

def ChapterCoverage.sections (c : ChapterCoverage) : List Nat :=
  c.core ++ c.optionalCS ++ c.optionalMath

theorem coverage_has_thirteen_chapters : coverage.length = 13 := by decide

/-- Every numbered section appears in exactly one coverage column. -/
theorem coverage_partitions_sections :
    (coverage.zip sectionCounts).all (fun (c, n) =>
      c.sections.length == n &&
      (List.range n).all (fun i => c.sections.contains (i + 1))) = true := by
  decide

inductive SectionRef where
  | chapter (chapterNumber sectionNumber : Nat)
  | appendix (appendix : Nat)
  deriving Repr, DecidableEq

open SectionRef in
def SectionRef.valid : SectionRef → Bool
  | chapter (c + 1) s =>
    match sectionCounts[c]? with
    | some count => (Nat.blt 0 s && Nat.ble s count)
    | none => false
  | chapter 0 _ => false
  | appendix a => (Nat.blt 0 a && Nat.ble a 3)

structure ExerciseUse where
  source : SectionRef
  exercise : Nat
  destination : SectionRef
  printedPages : List Nat
  deriving Repr

open SectionRef in
/-- Exercise references from the student introduction. Pages use printed numbering. -/
def exerciseUses : List ExerciseUse :=
  [⟨chapter 1 1, 42, chapter 1 3, [33]⟩,
   ⟨chapter 1 1, 43, chapter 1 3, [33]⟩,
   ⟨chapter 1 3, 11, chapter 1 6, [76]⟩,
   ⟨chapter 1 3, 12, chapter 1 6, [74, 76]⟩,
   ⟨chapter 1 3, 19, chapter 1 6, [76]⟩,
   ⟨chapter 1 3, 34, chapter 1 6, [76, 78]⟩,
   ⟨chapter 1 3, 46, chapter 12 2, [856]⟩,
   ⟨chapter 1 7, 18, chapter 1 7, [86]⟩,
   ⟨chapter 2 3, 74, chapter 2 3, [144]⟩,
   ⟨chapter 2 3, 81, chapter 2 5, [170]⟩,
   ⟨chapter 2 5, 15, chapter 2 5, [174]⟩,
   ⟨chapter 2 5, 16, chapter 2 5, [173]⟩,
   ⟨chapter 3 1, 45, chapter 3 1, [197]⟩,
   ⟨chapter 3 2, 74, chapter 11 2, [797]⟩,
   ⟨chapter 4 3, 37, chapter 4 1, [253]⟩,
   ⟨chapter 4 4, 2, chapter 4 6, [318]⟩,
   ⟨chapter 4 4, 44, chapter 7 2, [489]⟩,
   ⟨chapter 6 4, 21, chapter 7 2, [491]⟩,
   ⟨chapter 6 4, 25, chapter 7 4, [480]⟩,
   ⟨chapter 7 2, 15, chapter 7 2, [491]⟩,
   ⟨chapter 9 1, 26, chapter 9 4, [629]⟩,
   ⟨chapter 10 4, 59, chapter 11 1, [782]⟩,
   ⟨chapter 11 1, 15, chapter 11 1, [786]⟩,
   ⟨chapter 11 1, 30, chapter 11 1, [791]⟩,
   ⟨chapter 11 1, 48, chapter 11 2, [798]⟩,
   ⟨chapter 12 1, 12, chapter 12 3, [861]⟩,
   ⟨appendix 2, 4, chapter 8 3, [531]⟩]

theorem exerciseUses_count : exerciseUses.length = 27 := by decide

theorem exerciseUses_wellFormed :
    exerciseUses.all (fun r => r.source.valid && r.destination.valid &&
      Nat.blt 0 r.exercise && !r.printedPages.isEmpty &&
      r.printedPages.all (fun p => Nat.blt 0 p)) = true := by
  decide

end Rosen.DiscreteMaths.Preliminaries
