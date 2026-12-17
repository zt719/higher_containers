{-# OPTIONS --cubical #-}

-- Higher containers (Section 6.2 of the note): normal forms of the simply
-- typed λ-calculus with infinitary Σ and Π at kind ∗, as containers and
-- monomials in a kind context Φ.
--
--   Γ : Mon Φ   with  Γ.P x : Set                  occurrences of x
--                     Γ.R x p y : Cont (Φ ⊕ Ψ')    the argument y : Ψ' ⇒*
--                                                  at occurrence p
--   H : Cont Φ  with  H.S : Set,  H.M : H.S → Mon Φ
--
-- A normal form of kind Ψ ⇒* in context Φ is a container in Φ ⊕ Ψ.
-- The extensions are functors on environments:
--
--   Γ ρ = Π x. Π (p : Γ.P x). ρ x (Γ.R x p ρ)       H ρ = Σ (s : H.S). H.M s ρ

module HCont where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Sum as ⊎ using (_⊎_ ; inl ; inr)
open import Cubical.Data.Sum.Properties using (isSet⊎)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Constructions.BinProduct using (_×C_ ; _,F_)

open import Ends
open import Kinds

open Category hiding (_∘_)
open Functor
open Iso

------------------------------------------------------------------------
-- Π of functors into Set over an arbitrary type

module _ {C : Cat} where

  ΠT : (A : Type ℓ-zero) → (A → Functor C (SET ℓ-zero)) → Functor C (SET ℓ-zero)
  F-ob (ΠT A L) X = ((a : A) → ⟨ L a .F-ob X ⟩) , isSetΠ λ a → str (L a .F-ob X)
  F-hom (ΠT A L) f h a = L a .F-hom f (h a)
  F-id (ΠT A L) = funExt λ h → funExt λ a → funExt⁻ (L a .F-id) (h a)
  F-seq (ΠT A L) f g = funExt λ h → funExt λ a → funExt⁻ (L a .F-seq f g) (h a)

------------------------------------------------------------------------
-- Syntax

record Mon (Φ : Ctx) : Type₁
record Cont (Φ : Ctx) : Type₁

record Mon Φ where
  inductive
  pattern
  constructor mon
  field
    P : ∀ {Ψ} → Ψ ⇒* ∈ Φ → hSet ℓ-zero
    R : ∀ {Ψ} (x : Ψ ⇒* ∈ Φ) → ⟨ P x ⟩ → ∀ {Ψ'} → Ψ' ⇒* ∈ Ψ → Cont (Φ ⊕ Ψ')

record Cont Φ where
  inductive
  eta-equality
  constructor _◃_
  field
    S : hSet ℓ-zero
    M : ⟨ S ⟩ → Mon Φ

open Mon
open Cont

-- normal forms of kind A
Nf : Ctx → Ty → Type₁
Nf Φ (Ψ ⇒*) = Cont (Φ ⊕ Ψ)

-- all occurrences of all variables
Occ : ∀ {Φ} → Mon Φ → Type
Occ {Φ} Γ = Σ Ctx λ Ψ → Σ (Ψ ⇒* ∈ Φ) λ x → ⟨ P Γ x ⟩

------------------------------------------------------------------------
-- Extensions

⟦_⟧m : ∀ {Φ} → Mon Φ → Functor ⟦ Φ ⟧C (SET ℓ-zero)
⟦_⟧c : ∀ {Φ} → Cont Φ → Functor ⟦ Φ ⟧C (SET ℓ-zero)
⟦_⟧m {Φ} (mon P R) =
  ΠT (Σ Ctx λ Ψ → Σ (Ψ ⇒* ∈ Φ) λ x → ⟨ P x ⟩) λ (Ψ , x , p) →
    evF ∘F (proj x ,F tupleF Ψ (λ y → curryF ⟦ R x p y ⟧c))
⟦ H ⟧c = ΣF (S H) λ s → ⟦ M H s ⟧m

-- the arguments of an occurrence, as an object of the arity category
spineF : ∀ {Φ} (Γ : Mon Φ) {Ψ} (x : Ψ ⇒* ∈ Φ) (p : ⟨ P Γ x ⟩)
       → Functor ⟦ Φ ⟧C ⟦ Ψ ⟧C
spineF (mon P R) {Ψ} x p = tupleF Ψ (λ y → curryF ⟦ R x p y ⟧c)

-- a normal form of kind Ψ ⇒* denotes a functor into ⟦ Ψ ⇒* ⟧T
⟦_⟧nf : ∀ {Φ Ψ} → Cont (Φ ⊕ Ψ) → Functor ⟦ Φ ⟧C ⟦ Ψ ⇒* ⟧T
⟦ t ⟧nf = curryF ⟦ t ⟧c

------------------------------------------------------------------------
-- Every monomial is connected:  Γ 1 = 1

connectedMon : ∀ {Φ} (Γ : Mon Φ) → isContr ⟨ ⟦ Γ ⟧m .F-ob (1E Φ) ⟩
connectedMon {Φ} (mon P R) = isContrΠ λ (Ψ , x , p) →
  subst (λ (F : ⟦ Ψ ⇒* ⟧T .ob) → isContr ⟨ F .F-ob (spineF (mon P R) x p .F-ob (1E Φ)) ⟩)
        (sym (proj-1E x)) isContrUnit

------------------------------------------------------------------------
-- Products of monomials: concatenate the occurrences of every variable

_⊗_ : ∀ {Φ} → Mon Φ → Mon Φ → Mon Φ
_⊗_ {Φ} Γ Δ = mon P' R'
  where
  P' : ∀ {Ψ} → Ψ ⇒* ∈ Φ → hSet ℓ-zero
  P' x = (⟨ P Γ x ⟩ ⊎ ⟨ P Δ x ⟩) , isSet⊎ (str (P Γ x)) (str (P Δ x))
  R' : ∀ {Ψ} (x : Ψ ⇒* ∈ Φ) → ⟨ P' x ⟩ → ∀ {Ψ'} → Ψ' ⇒* ∈ Ψ → Cont (Φ ⊕ Ψ')
  R' x (inl p) = R Γ x p
  R' x (inr q) = R Δ x q

-- a monomial times a container
_⊗C_ : ∀ {Φ} → Mon Φ → Cont Φ → Cont Φ
Γ ⊗C H = S H ◃ λ s → Γ ⊗ M H s

-- (Γ ⊗ Δ) ρ ≅ Γ ρ × Δ ρ
⊗Iso : ∀ {Φ} (Γ Δ : Mon Φ) (ρ : Env Φ)
     → Iso ⟨ ⟦ Γ ⊗ Δ ⟧m .F-ob ρ ⟩ (⟨ ⟦ Γ ⟧m .F-ob ρ ⟩ × ⟨ ⟦ Δ ⟧m .F-ob ρ ⟩)
fun (⊗Iso (mon P R) (mon Q L) ρ) h =
  (λ (Ψ , x , p) → h (Ψ , x , inl p)) , (λ (Ψ , x , q) → h (Ψ , x , inr q))
inv (⊗Iso (mon P R) (mon Q L) ρ) (g , d) (Ψ , x , inl p) = g (Ψ , x , p)
inv (⊗Iso (mon P R) (mon Q L) ρ) (g , d) (Ψ , x , inr q) = d (Ψ , x , q)
rightInv (⊗Iso (mon P R) (mon Q L) ρ) (g , d) = refl
leftInv (⊗Iso (mon P R) (mon Q L) ρ) h = funExt λ
  { (Ψ , x , inl p) → refl
  ; (Ψ , x , inr q) → refl }
