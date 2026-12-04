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

## Note: type-checking with older Agda

`src/Prelude.agda` uses `Type` from `Agda.Primitive`, and Agda 2.6.5 doesn't provide it.
To check the code with 2.6.5, use a scratch copy of `src` in which `Prelude.agda` has

```agda
open import Agda.Primitive public renaming (Set to Type; Setω to Typeω)
```
