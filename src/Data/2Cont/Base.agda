{-# OPTIONS --cubical #-}

module Data.2Cont.Base where

open import Prelude
open import Data.Cont

------------------------------------------------------------------------
-- Definition
--
-- Second-order containers and monomials are defined mutually: a
-- container is a family of monomials indexed by shapes, and a monomial
-- gives the exponents of X and F, and for every occurrence of F the
-- inner container to which it is applied.
--
--   M (F , X) = (PX → X) × Π (p : PF). F (RF p (F , X))     monomial
--   H (F , X) = Σ (s : S). M s (F , X)                      sum of monomials
--
-- Uncurried, such a container is a functor [Set,Set] × Set → Set, i.e. a
-- copresheaf on 𝒞 = [Set,Set] × Set, with representables
--   𝒞 ((G , A) , -) = Nat (G , -) × (A → -).
-- Containers of kind (* → *) → * are the special case PX = ⊥.

mutual
  record 2Cont : Type₁ where
    pattern
    inductive
    constructor _◃_
    field
      S : Type
      M : S → 2Mon

  record 2Mon : Type₁ where
    inductive
    eta-equality
    constructor _+_+_
    field
      PX : Type
      PF : Type
      RF : PF → 2Cont

------------------------------------------------------------------------
-- Type interpretation

2⟦_⟧ : 2Cont → (Type → Type) → Type → Type
2⟦_⟧ᵐ : 2Mon → (Type → Type) → Type → Type

2⟦ S ◃ M ⟧ F X = Σ[ s ∈ S ] 2⟦ M s ⟧ᵐ F X
2⟦ PX + PF + RF ⟧ᵐ F X = (PX → X) × ((pF : PF) → F (2⟦ RF pF ⟧ F X))

------------------------------------------------------------------------
-- Functor interpretation

appS : 2Cont → Cont → Type
appSᵐ : 2Mon → Cont → Type

appS (S ◃ M) F = Σ[ s ∈ S ] appSᵐ (M s) F
appSᵐ (PX + PF + RF) (T ◃ Q) = (pF : PF) → Σ[ t ∈ T ] (Q t → appS (RF pF) (T ◃ Q))

appP : (H : 2Cont) (F : Cont) → appS H F → Type
appPᵐ : (N : 2Mon) (F : Cont) → appSᵐ N F → Type

appP (S ◃ M) F (s , f) = appPᵐ (M s) F f
appPᵐ (PX + PF + RF) (T ◃ Q) f =
  PX ⊎ Σ[ pF ∈ PF ] let (t , g) = f pF in Σ[ q ∈ Q t ] appP (RF pF) (T ◃ Q) (g q)

app : 2Cont → Cont → Cont
app H F = appS H F ◃ appP H F

appS₁ : (H : 2Cont) {TQ UV : Cont} → TQ →ᶜ UV → appS H TQ → appS H UV
appSᵐ₁ : (N : 2Mon) {TQ UV : Cont} → TQ →ᶜ UV → appSᵐ N TQ → appSᵐ N UV

appS₁ (S ◃ M) α (s , f) = s , appSᵐ₁ (M s) α f
appSᵐ₁ (PX + PF + RF) {T ◃ Q} {U ◃ V} (αS ◃ αP) f pF =
  let (t , g) = f pF in αS t , λ v → appS₁ (RF pF) (αS ◃ αP) (g (αP t v))

appP₁ : (H : 2Cont) {TQ UV : Cont} (α : TQ →ᶜ UV)
        (s : appS H TQ) → appP H UV (appS₁ H α s) → appP H TQ s
appPᵐ₁ : (N : 2Mon) {TQ UV : Cont} (α : TQ →ᶜ UV)
         (f : appSᵐ N TQ) → appPᵐ N UV (appSᵐ₁ N α f) → appPᵐ N TQ f

appP₁ (S ◃ M) α (s , f) p = appPᵐ₁ (M s) α f p
appPᵐ₁ (PX + PF + RF) {T ◃ Q} {U ◃ V} (αS ◃ αP) f (inj₁ pX) = inj₁ pX
appPᵐ₁ (PX + PF + RF) {T ◃ Q} {U ◃ V} (αS ◃ αP) f (inj₂ (pF , v , rp)) =
  let (t , g) = f pF in
    inj₂ (pF , αP t v , appP₁ (RF pF) (αS ◃ αP) (g (αP t v)) rp)

app₁ : (H : 2Cont) {TQ UV : Cont} → TQ →ᶜ UV → app H TQ →ᶜ app H UV
app₁ H α = appS₁ H α ◃ appP₁ H α
