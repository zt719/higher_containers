# TODO for the post-proceedings paper

## 1. Prove that glued second-order container morphisms form a category

The paper (`sections/second.tex`, label `conj:2contcat`) currently states this as a
*conjecture*:

> Second-order containers and their morphisms form a (wild) category.

The current Agda status:

- Identity, composition and the category laws are proved only for the *naive* morphisms
  without gluing (`src/Data/2Cont/Morphism.agda`, `src/Data/2Cont/Properties.agda`).
- The *glued* morphisms of the paper's Definition 19 are `_⇒_` in
  `src/Data/2ContFX.agda`. They don't have an identity or a composition yet.

Plan:

- **Identity:** weakening `Γ ⊗C H ⇒ H`, which forgets the surrounding monomial. It is
  defined by structural recursion.
- **Composition:** β's recursive component lives in the context of the intermediate
  monomial `N t`. It has to be *reindexed* along α's action on the monomial
  (`M s → N t`). Where β's F-position points back into J, it is also *composed* with α's
  recursive component in the extended context. Composition and reindexing are mutually
  recursive, so this is effectively hereditary substitution for the second-order
  calculus.
- **Laws:** these need substitution lemmas, for example that reindexing along the
  identity is the identity and that reindexing commutes with composition.
- **Possible problems:**
  - Contexts built with `⊗` reassociate (`Γ ⊗ (Δ ⊗ M)` vs `(Γ ⊗ Δ) ⊗ M`), so the laws
    may hold only up to isomorphism.
  - The termination checker may require restructuring the recursion.
- **Related work:** the higher-order `NeHom` (`agda/HHom.lagda.tex`) needs the same
  machinery.

When this is proved, turn the conjecture into a proposition and link the module.

## 2. Link code parts from the paper after tidying the code

The repository link is already in the paper: `\supplementdetails` in `main.tex` and a
sentence in `sections/settings.tex`. Once the Agda code has been tidied, link the
individual definitions and the "See formalization" proofs to the specific modules.
Ideally the links should point to a tagged commit or permalink, so they don't go stale.

## 3. Fix hereditary substitution for neutral terms

In `src/Data/HCont.agda` (around line 165), the neutral case of `_[_:=_]` is:

```agda
ne (S ◃ P ◃ R) [ x := u ] = ne (S ◃ P′ ◃ R′)
  where P′ y s = P (wkv x y) s
        R′ y s p = R (wkv x y) s p < x := u >
```

This drops the positions of `x` itself. `u` is never inserted there; it is only pushed
into the spines of the other variables. So occurrences of `x` silently disappear, and
`◇` is never called recursively.

The paper (`sections/higher.tex`, after Definition 23) now describes the intended
definition. Each position `p` of `x` is replaced by the normal form
`u ◇ (R x s p < x := u >)`, which has kind `*`. These normal forms are multiplied into
the monomial using `×nf` / `Πnf` / `Σnf`. Termination is lexicographic:

- `_[_:=_]` and `_<_:=_>` keep the kind of `x` fixed and recurse on structurally
  smaller terms.
- `◇` / `napp` substitute only at the argument kinds of `A`, which are structurally
  smaller.

Agda will probably need the kind made explicit to see this, as in Keller–Altenkirch.
The algebraic operations on `Nf` are currently defined *after* substitution, so they
need to move before it, or become part of the mutual block.

## 4. Notation for container composition

Thorsten's margin comment asks for `∘ᶜ` for composition of containers (functor
composition, Definition 4 in the paper). In the Agda, however:

- `_⊚ᶜ_` (`src/Data/Cont/Categorical.agda`) is composition of *containers*.
- `_∘ᶜ_` (`src/Data/Cont/Morphism.agda`) is composition of container *morphisms*.

For now the paper uses `⊚ᶜ` to match the code. During the code tidy-up, decide whether to
rename `_⊚ᶜ_` → `_∘ᶜ_` and give morphism composition another name, e.g. `_·ᶜ_`. Then
update the paper: `sections/basics.tex`, `code/categorical.tex`, `code/bushsigcont.tex`,
`code/equationsp.tex`.

## 5. Prove: the inductive Bush represents functions on finite subtree-closed sets of trees

Conjecture (Thorsten): just as `Bush∞ X ≃ (BTree → X)`, the *inductive* `Bush X` represents
functions defined on a finite subset of binary trees that is closed under subtrees:

    Bush X ≃ Σ (U : finite subset of BTree, closed under subtrees) (U → X)

Intuitively, `[]` is the empty set. `x :: b` puts `x` at the root `leaf`, and the nested
`b : Bush (Bush X)` describes, for the left subtrees, a bush of values for the right
subtrees.

To do: make the statement precise, in particular how "finite" and "closed under subtrees"
are represented. Then prove it in Agda and state it in Section 4 of the paper; currently
it is mentioned there as a conjecture.

## Note: type-checking with older Agda

`src/Prelude.agda` uses `Type` from `Agda.Primitive`, and Agda 2.6.5 doesn't provide it.
To check the code with 2.6.5, use a scratch copy of `src` in which `Prelude.agda` has

```agda
open import Agda.Primitive public renaming (Set to Type; Setω to Typeω)
```
