# TODO for the post-proceedings paper

## 1. Prove that glued second-order container morphisms form a category — DONE

The paper (`sections/second.tex`, label `conj:2contcat`) currently states this as a
*conjecture*:

> Second-order containers and their morphisms form a (wild) category.

The current Agda status:

- (Old status) Identity, composition and the category laws were proved only for the
  *naive* morphisms without gluing (the former `src/Data/2Cont/Morphism.agda` and
  `src/Data/2Cont/Properties.agda`, now removed).
- The *glued* morphisms of the paper's Definition 19 were `_⇒_` in Thorsten's
  `src/Data/2ContFX.agda`, now merged into `src/Data/2Cont/`.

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

**Progress (local, not yet pushed):** done in `src/Data/2Cont/` (formerly `NewNew2Cont`), which uses the
paper's mutual `2Cont`/`2Mon` definition with the same glued morphisms as the
former `Data.2ContFX._⇒_` (its `_⊗C_` is our `_⋉_`). `2ContF`/`2ContFX` have been merged in.

- `Morphism.agda`: `_⋉_`, `_→²ᶜ_`, the type interpretation `⟦_⟧→²ᶜ` and the
  functor interpretation `app→²ᶜ : H →²ᶜ J → (F : Cont) → app H F →ᶜ app J F`.
- `Category.agda`: `id²ᶜ`, `_∘²ᶜ_`, `lunit²ᶜ`, `runit²ᶜ` and `assoc²ᶜ`. The laws are
  **paths**, not just isomorphisms, and there are no postulates or termination pragmas.
  Composition avoids mutual reindexing. Renamings `_→ʳ_` (morphisms ignoring the
  context) act on both sides (`_◂_`, `_▸_`). The composite's recursive component is
  `βRF ∘²ᶜ ⟨ (α ∣²ᶜ s) ◂ π₁ʳ , αRF ⟩`, with pairing `⟨_,_⟩ : H →²ᶜ ⌜ N ⌝ → H →²ᶜ K → H →²ᶜ N ⋉ K`.
- `Example.agda`: α from Example (pairing under F), with `refl` checks.

The paper now states this as `prop:2contcat` (Section 5), with a pointer to
`Data.2Cont.Category`. Still open: the higher-order `NeHom`
(`src/Data/HCont/Morphism.agda`) so far has only the identity; composition is still to do.

## 2. Link code parts from the paper after tidying the code

The repository link is already in the paper: `\supplementdetails` in `main.tex` and a
sentence in `sections/settings.tex`. Once the Agda code has been tidied, link the
individual definitions and the "See formalization" proofs to the specific modules.
Ideally the links should point to a tagged commit or permalink, so they don't go stale.

## 3. Fix hereditary substitution for neutral terms — DONE

In the old `src/Data/HCont.agda` (around line 165; now replaced), the neutral case of `_[_:=_]` was:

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

**Progress (local, not yet pushed):** `src/Data/HCont/Base.agda` (formerly `NewNewHCont`) has the
intended definition, with the mutual `Ne`/`Mon` presentation of the paper. Each position
`p` of `x` becomes `arg s p = en (u ◇ subᵐ (M s) x p x u)`, the shape is
`Σ[ s ∈ S ] ((p : P x s) → Ne.S (arg s p))`, and the positions of `y` are those of
`wkv x y` plus those inside the `arg`s. Agda accepts it without termination pragmas.
The helper `subᵐ`, which substitutes into the spine at a position of a monomial, is
what makes the termination checker see the structural descent. The correctness lemma
`H⟦ napp t u ⟧ ≡ H⟦ t ⟧ H⟦ u ⟧` is proved in `src/Data/HCont/Correctness.agda`
(using `src/Univalence.agda`), and stated in the paper as `prop:napp-correct`.
For it, `wkMon` was redefined via `wkP`/`wkR` (recursion on `x`) instead of `with eq x y`.
Also proved: η-expansion is correct (`nvarL : ⟦ nvar x ⟧ γ ≡ ⟦ x ⟧v γ`; `nvar` now uses
`varP`/`varR`, and `ne2nf` uses a top-level `shiftNe`). With both, the no-go theorem
(`sections/nogo.tex`) is fully formal in `src/Data/HCont/NoGo.agda`: from any `HW` with
`HW-fix` (module parameters, not postulates) it derives `⊥`.

## 4. Notation for container composition — DONE

The identity container and container composition (Definition 4) are now `Idᶜ` and
`_◯ᶜ_`, in both `src/Data/Cont/Categorical.agda` and the paper (they were `Iᶜ`/`1ᶜ` and
`_⊚ᶜ_`). `idᶜ` and `_∘ᶜ_` remain the identity and composition of container *morphisms*.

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
