{-# OPTIONS --cubical #-}

-- Second-order containers (Section 4.1 of the note), as functors
--   (Set → Set) → Set.
--
--   Γ : Mon   with  Γ.P : Set,  Γ.R : Γ.P → Cont₂
--   H : Cont₂ with  H.S : Set,  H.M : H.S → Mon
--
--   Γ F = (p : Γ.P) → F (Γ.R p F)        H F = Σ (s : H.S). H.M s F
--
-- and their morphisms (Section 4.3), read off from the derivation.

module Cont2 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Sum as ⊎ using (_⊎_ ; inl ; inr)
open import Cubical.Data.Sum.Properties using (isSet⊎)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets

open import Ends
open import Categories using (Fun ; FUN ; constF ; FUN-terminal)

open Category hiding (_∘_)
open Functor
open Iso

private
  variable
    ℓC ℓC' ℓ ℓ' : Level

------------------------------------------------------------------------
-- Π of functors into Set, and natural transformations into it

module _ {C : Category ℓC ℓC'} where

  ΠF : (P : hSet ℓ) → (⟨ P ⟩ → Functor C (SET ℓ)) → Functor C (SET ℓ)
  F-ob (ΠF P L) X = ((p : ⟨ P ⟩) → ⟨ L p .F-ob X ⟩) , isSetΠ λ p → str (L p .F-ob X)
  F-hom (ΠF P L) f h p = L p .F-hom f (h p)
  F-id (ΠF P L) = funExt λ h → funExt λ p → funExt⁻ (L p .F-id) (h p)
  F-seq (ΠF P L) f g = funExt λ h → funExt λ p → funExt⁻ (L p .F-seq f g) (h p)

  -- ∫_X K X → (p : P) → L p X  ≅  (p : P) → ∫_X K X → L p X
  natΠ : (K : Functor C (SET ℓ')) (P : hSet ℓ) (L : ⟨ P ⟩ → Functor C (SET ℓ))
       → Iso (Nat K (ΠF P L)) ((p : ⟨ P ⟩) → Nat K (L p))
  fun (natΠ K P L) α p =
    wedge (λ X k → at α X k p) (λ f → funExt λ k → funExt⁻ (funExt⁻ (nat α f) k) p)
  inv (natΠ K P L) β =
    wedge (λ X k p → at (β p) X k) (λ f → funExt λ k → funExt λ p → funExt⁻ (nat (β p) f) k)
  rightInv (natΠ K P L) β = funExt λ p → End≡ λ X → refl
  leftInv (natΠ K P L) α = End≡ λ X → refl

------------------------------------------------------------------------
-- Application  F ↦ F (K F)  for K : (Set → Set) → Set

appF : Functor FUN (SET ℓ-zero) → Functor FUN (SET ℓ-zero)
F-ob (appF K) F = F .F-ob (K .F-ob F)
F-hom (appF K) {F} {F'} α x = at α (K .F-ob F') (F .F-hom (K .F-hom α) x)
F-id (appF K) {F} = funExt λ x →
  cong (λ (h : ⟨ K .F-ob F ⟩ → ⟨ K .F-ob F ⟩) → F .F-hom {K .F-ob F} {K .F-ob F} h x) (K .F-id {F}) ∙ funExt⁻ (F .F-id) x
F-seq (appF K) {F} {F'} {F''} α β = funExt λ x →
  cong (at β (K .F-ob F''))
    ( cong (λ h → at α (K .F-ob F'') (F .F-hom h x)) (K .F-seq α β)
    ∙ cong (at α (K .F-ob F'')) (funExt⁻ (F .F-seq (K .F-hom α) (K .F-hom β)) x)
    ∙ sym (funExt⁻ (nat α (K .F-hom β)) (F .F-hom (K .F-hom α) x)))

------------------------------------------------------------------------
-- Syntax

record Mon : Type₁
record Cont₂ : Type₁

record Mon where
  inductive
  pattern
  constructor mon
  field
    P : hSet ℓ-zero
    R : ⟨ P ⟩ → Cont₂

record Cont₂ where
  inductive
  eta-equality
  constructor _◃_
  field
    S : hSet ℓ-zero
    M : ⟨ S ⟩ → Mon

open Mon
open Cont₂

------------------------------------------------------------------------
-- Extensions

⟦_⟧m : Mon → Functor FUN (SET ℓ-zero)
⟦_⟧c : Cont₂ → Functor FUN (SET ℓ-zero)

⟦ mon P R ⟧m = ΠF P λ p → appF (ΣF (S (R p)) λ s → ⟦ M (R p) s ⟧m)
⟦ H ⟧c = ΣF (S H) λ s → ⟦ M H s ⟧m

-- every monomial is connected: Γ 1 = 1
connectedMon : (Γ : Mon) → isContr ⟨ ⟦ Γ ⟧m .F-ob (fst FUN-terminal) ⟩
connectedMon (mon P R) = isContrΠ λ p → isContrUnit

------------------------------------------------------------------------
-- Products:  ⊗ concatenates occurrences, ⊗C distributes over shapes

_⊗_ : Mon → Mon → Mon
Γ ⊗ Δ = mon ((⟨ P Γ ⟩ ⊎ ⟨ P Δ ⟩) , isSet⊎ (str (P Γ)) (str (P Δ))) (⊎.rec (R Γ) (R Δ))

_⊗C_ : Mon → Cont₂ → Cont₂
Γ ⊗C H = S H ◃ λ s → Γ ⊗ M H s

------------------------------------------------------------------------
-- Morphisms
--
--   f.S : H.S → J.S
--   f.P : (s : H.S) → (J.M (f.S s)).P → (H.M s).P
--   f.R : (s : H.S) (q : (J.M (f.S s)).P)
--       → H.M s ⊗C (H.M s).R (f.P s q)  ⇒  (J.M (f.S s)).R q
--
-- by recursion on the target J.

record _⇒_ (H J : Cont₂) : Type where
  inductive
  eta-equality
  field
    S : ⟨ Cont₂.S H ⟩ → ⟨ Cont₂.S J ⟩
    P : (s : ⟨ Cont₂.S H ⟩) → ⟨ Mon.P (Cont₂.M J (S s)) ⟩ → ⟨ Mon.P (Cont₂.M H s) ⟩
    R : (s : ⟨ Cont₂.S H ⟩) (q : ⟨ Mon.P (Cont₂.M J (S s)) ⟩)
      → (Cont₂.M H s ⊗C Mon.R (Cont₂.M H s) (P s q)) ⇒ Mon.R (Cont₂.M J (S s)) q
