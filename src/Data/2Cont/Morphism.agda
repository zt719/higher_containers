{-# OPTIONS --cubical #-}

module Data.2Cont.Morphism where

open import Prelude
open import Data.Cont
open import Data.2Cont.Base hiding (_+_+_)

------------------------------------------------------------------------
-- Gluing a monomial onto a second-order container: the shapes are those
-- of the container, and at every shape the positions of the monomial
-- are added.

infixr 5 _⋉_
_⋉_ : 2Mon → 2Cont → 2Cont
N ⋉ K = S ◃ λ s → record
  { PX = PX ⊎ 2Mon.PX (M s)
  ; PF = PF ⊎ 2Mon.PF (M s)
  ; RF = λ { (inj₁ pF) → RF pF ; (inj₂ qF) → 2Mon.RF (M s) qF } }
  where
  open 2Mon N
  open 2Cont K

------------------------------------------------------------------------
-- Morphisms
--
-- Shapes go forwards and both kinds of positions go backwards. At an
-- F-position, the inner morphism sees the inner container together
-- with the whole surrounding monomial M s.
--
-- This definition is derived via Yoneda: first-order style (shapes
-- forwards, X- and F-positions backwards), plus a recursive component,
-- a morphism between the inner containers in the context of the source
-- monomial. That context is absorbed into the source of the recursive
-- call by gluing (M s ⋉ H ≅ M s × H):
--
--   Nat (Σ s. M s , J) ≅ (S ◃ M) →²ᶜ J
--
-- by Yoneda, the X-lemma, the Key Lemma, and the type-theoretic axiom
-- of choice (see morphisms/morphisms.tex).

infixr 0 _→²ᶜ_
record _→²ᶜ_ (H J : 2Cont) : Type where
  pattern
  inductive
  constructor _◃_+_+_
  open 2Cont H
  open 2Cont J renaming (S to T ; M to N)
  open 2Mon
  field
    fS : S → T
    fPX : (s : S) → PX (N (fS s)) → PX (M s)
    fPF : (s : S) → PF (N (fS s)) → PF (M s)
    fRF : (s : S) (qF : PF (N (fS s)))
        → M s ⋉ RF (M s) (fPF s qF) →²ᶜ RF (N (fS s)) qF

------------------------------------------------------------------------
-- Type interpretation

-- An element of a monomial and one of K give an element of N ⋉ K.

2pair : (N : 2Mon) (K : 2Cont) {F : Type → Type} {X : Type}
      → 2⟦ N ⟧ᵐ F X → 2⟦ K ⟧ F X → 2⟦ N ⋉ K ⟧ F X
2pair N (S ◃ M) (k , f) (s , l , g) =
  s , case k l , λ { (inj₁ pF) → f pF ; (inj₂ qF) → g qF }

-- F must be functorial: the inner morphism acts underneath F.

⟦_⟧→²ᶜ : {H J : 2Cont} → H →²ᶜ J
       → (X : Type) (F : Type → Type) {F₁ : {X Y : Type} → (X → Y) → F X → F Y}
       → 2⟦ H ⟧ F X → 2⟦ J ⟧ F X
⟦_⟧→²ᶜ {S ◃ M} {T ◃ N} (αS ◃ αPX + αPF + αRF) X F {F₁} (s , k , f) =
  αS s , k ∘ αPX s , λ qF → let pF = αPF s qF in
    F₁ (λ r → ⟦ αRF s qF ⟧→²ᶜ X F {F₁} (2pair (M s) (2Mon.RF (M s) pF) (k , f) r)) (f pF)

------------------------------------------------------------------------
-- Functor interpretation

pairS : (N : 2Mon) (K : 2Cont) (F : Cont) → appSᵐ N F → appS K F → appS (N ⋉ K) F
pairS N (S ◃ M) (T ◃ Q) f (s , g) =
  s , λ { (inj₁ pF) → f pF ; (inj₂ qF) → g qF }

splitP : (N : 2Mon) (K : 2Cont) (F : Cont) (x : appSᵐ N F) (y : appS K F)
       → appP (N ⋉ K) F (pairS N K F x y) → appPᵐ N F x ⊎ appP K F y
splitP N (S ◃ M) (T ◃ Q) x y (inj₁ (inj₁ pX)) = inj₁ (inj₁ pX)
splitP N (S ◃ M) (T ◃ Q) x y (inj₁ (inj₂ qX)) = inj₂ (inj₁ qX)
splitP N (S ◃ M) (T ◃ Q) x y (inj₂ (inj₁ pF , p)) = inj₁ (inj₂ (pF , p))
splitP N (S ◃ M) (T ◃ Q) x y (inj₂ (inj₂ qF , p)) = inj₂ (inj₂ (qF , p))

app→²ᶜS : {H J : 2Cont} → H →²ᶜ J → (F : Cont) → appS H F → appS J F
app→²ᶜS {S ◃ M} {T ◃ N} (αS ◃ αPX + αPF + αRF) (U ◃ Q) (s , f)
  = αS s , λ qF → let pF = αPF s qF ; (u , g) = f pF in
      u , λ q → app→²ᶜS (αRF s qF) (U ◃ Q) (pairS (M s) (2Mon.RF (M s) pF) (U ◃ Q) f (g q))

app→²ᶜP : {H J : 2Cont} (α : H →²ᶜ J) (F : Cont) (s : appS H F)
        → appP J F (app→²ᶜS α F s) → appP H F s
app→²ᶜP {S ◃ M} {T ◃ N} (αS ◃ αPX + αPF + αRF) (U ◃ Q) (s , f) (inj₁ pX) =
  inj₁ (αPX s pX)
app→²ᶜP {S ◃ M} {T ◃ N} (αS ◃ αPX + αPF + αRF) (U ◃ Q) (s , f) (inj₂ (qF , q , rp)) =
  let pF = αPF s qF ; (u , g) = f pF ; R = 2Mon.RF (M s) pF in
    case id (λ p → inj₂ (pF , q , p))
      (splitP (M s) R (U ◃ Q) f (g q)
        (app→²ᶜP (αRF s qF) (U ◃ Q) (pairS (M s) R (U ◃ Q) f (g q)) rp))

app→²ᶜ : {H J : 2Cont} → H →²ᶜ J → (F : Cont) → app H F →ᶜ app J F
app→²ᶜ α F = app→²ᶜS α F ◃ app→²ᶜP α F
