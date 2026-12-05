# First-Year Mathematics in Lean 4

This directory brings together Lean 4 formalizations for a first-year mathematics study track. The collections use Mathlib to formalize selected definitions, theorems, and exercises from the books below. Coverage varies by collection.

## Collections

| Subject | Book or collection | Author |
| --- | --- | --- |
| Mathematical foundations | [Lenguaje Matemático. Conjuntos y Números](mathematical_language/) | |
| Discrete mathematics | [Discrete Mathematics and Its Applications](RosenDiscreteMaths/) | Kenneth H. Rosen |
| Calculus | [Calculus](calculus/) | Michael Spivak |
| Multivariable calculus and related topics | [Calculus, Volume II](Calculus%20Vol2%20Tom%20Apostol/) | Tom M. Apostol |
| Linear algebra | [Strang’s Linear Algebra](Linear%20Algebra%20Strang/) | Gilbert Strang |
| Linear algebra | [Linear Algebra Done Right — chapter files](Linear%20Agebra%20Done%20Right/) | Sheldon Axler |
| Linear algebra | [Linear Algebra Done Right — project documentation](Linear%20Algebra%20Done%20Right/) | Sheldon Axler |
| Geometry | [Geometry: Euclid and Beyond](Geometry%3A%20Euclid%20and%20Beyond%20%20%20Robin%20Hartshorne/) | Robin Hartshorne |
| Statistics | [Introduction to the Practice of Statistics](Introduction%20to%20the%20Practice%20of%20Statistics%20David%20S%20Moore/) | David S. Moore and coauthors |

## Checking the Lean proofs

Open a collection and check its README for chapter coverage and toolchain details. From a compatible Mathlib checkout, run the following command with the path to the file you want to check.

```bash
lake env lean -DwarningAsError=true "/absolute/path/to/chapter.lean"
```

For a concrete example, see the [Apostol build instructions](Calculus%20Vol2%20Tom%20Apostol/readme.md#check-a-lean-file), which list the Lean version and Mathlib revision used for that collection.
