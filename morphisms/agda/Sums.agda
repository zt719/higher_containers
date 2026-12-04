{-# OPTIONS --cubical #-}

-- Ends and sums.
--
-- (vi) If C has an initial object, ends commute with Σ over a set:
--        ∫_X Σ (t : T). Q t X X  ≅  Σ (t : T). ∫_X Q t X X
--      Binary sums are the case T = 2.
--
-- Lemma 5 (connected functors).  If C has a terminal object 1 and
--   Δ 1 is contractible, then
--        ∫_X Δ X → Σ (t : T). L t X  ≅  Σ (t : T). ∫_X Δ X → L t X
--
-- Both proofs show that the tag t of a wedge is the same everywhere,
-- by transporting it along the unique maps out of 0 (into 1).

module Sums where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.Initial
open import Cubical.Categories.Limits.Terminal

open import Ends

open Category hiding (_∘_)
open Functor
open Iso
open Prof

private
  variable
    ℓC ℓC' ℓ ℓ' ℓT : Level

------------------------------------------------------------------------
-- A path in a Σ-type over a set, seen through two other paths in the base

substΣ≡ : {T : Type ℓT} (isSetT : isSet T) (R : T → Type ℓ)
          {a b c : T} {u : R a} {v : R b}
        → (a , u) ≡ (b , v) → (q : a ≡ c) (r : b ≡ c)
        → subst R q u ≡ subst R r v
substΣ≡ isSetT R {u = u} {v} e q r =
    cong (λ q' → subst R q' u) (isSetT _ _ q (cong fst e ∙ r))
  ∙ substComposite R (cong fst e) r u
  ∙ cong (subst R r) (fromPathP (λ i → snd (e i)))

module _ {C : Category ℓC ℓC'} where

  ----------------------------------------------------------------------
  -- (vi) Ends commute with Σ over a set, given an initial object

  ΣP : (T : hSet ℓT) → (⟨ T ⟩ → Prof C ℓ) → Prof C (ℓ-max ℓT ℓ)
  P (ΣP T Q) x y = Σ ⟨ T ⟩ λ t → P (Q t) x y
  isSetP (ΣP T Q) = isSetΣ (str T) λ t → isSetP (Q t)
  lmap (ΣP T Q) f (t , k) = t , lmap (Q t) f k
  rmap (ΣP T Q) f (t , k) = t , rmap (Q t) f k

  module _ (0C : Initial C) (T : hSet ℓT) (Q : ⟨ T ⟩ → Prof C ℓ) where

    private
      O = fst 0C
      ! : (y : C .ob) → C [ O , y ]
      ! y = fst (snd 0C y)

      R : C .ob → C .ob → ⟨ T ⟩ → Type ℓ
      R x y t = P (Q t) x y

      module _ (α : End (ΣP T Q)) where
        t₀ : ⟨ T ⟩
        t₀ = fst (at α O)

        -- the tag at y is the tag at 0
        τ : (y : C .ob) → fst (at α y) ≡ t₀
        τ y = sym (cong fst (nat α (! y)))

        cmp : (y : C .ob) → P (Q t₀) y y
        cmp y = subst (R y y) (τ y) (snd (at α y))

        cmp-nat : ∀ {x y} (f : C [ x , y ])
                 → rmap (Q t₀) f (cmp x) ≡ lmap (Q t₀) f (cmp y)
        cmp-nat {x} {y} f =
            sym (substCommSlice (R x x) (R x y) (λ t → rmap (Q t) f) (τ x) _)
          ∙ substΣ≡ (str T) (R x y) (nat α f) (τ x) (τ y)
          ∙ substCommSlice (R y y) (R x y) (λ t → lmap (Q t) f) (τ y) _

    endΣ : Iso (End (ΣP T Q)) (Σ ⟨ T ⟩ λ t → End (Q t))
    fun endΣ α = t₀ α , wedge (cmp α) (cmp-nat α)
    inv endΣ (t , β) = wedge (λ y → t , at β y) (λ f → cong (t ,_) (nat β f))
    rightInv endΣ (t , β) =
      ΣPathP (refl , End≡ λ y → transportRefl (at β y))
    leftInv endΣ α = End≡ λ y →
      ΣPathP (sym (τ α y) , symP (subst-filler (R y y) (τ α y) (snd (at α y))))

  ----------------------------------------------------------------------
  -- Lemma 5: a connected functor maps into one summand

  module _ (1C : Terminal C) (Δ : Functor C (SET ℓ)) (isContrΔ1 : isContr ⟨ Δ .F-ob (fst 1C) ⟩)
           (T : hSet ℓ') (L : ⟨ T ⟩ → Functor C (SET ℓ')) where

    private
      𝟙 = fst 1C
      ! : (y : C .ob) → C [ y , 𝟙 ]
      ! y = fst (snd 1C y)

      R : C .ob → ⟨ T ⟩ → Type ℓ'
      R x t = ⟨ L t .F-ob x ⟩

      module _ (α : Nat Δ (ΣF T L)) where
        t₁ : ⟨ T ⟩
        t₁ = fst (at α 𝟙 (fst isContrΔ1))

        -- the tag of α X d is the tag of α 1 *
        τ : (X : C .ob) (d : ⟨ Δ .F-ob X ⟩) → fst (at α X d) ≡ t₁
        τ X d = cong fst (funExt⁻ (nat α (! X)) d)
              ∙ cong (λ e → fst (at α 𝟙 e)) (sym (snd isContrΔ1 _))

        cmp : (X : C .ob) → ⟨ Δ .F-ob X ⟩ → ⟨ L t₁ .F-ob X ⟩
        cmp X d = subst (R X) (τ X d) (snd (at α X d))

        cmp-nat : ∀ {X Y} (f : C [ X , Y ]) (d : ⟨ Δ .F-ob X ⟩)
                 → L t₁ .F-hom f (cmp X d) ≡ cmp Y (Δ .F-hom f d)
        cmp-nat {X} {Y} f d =
            sym (substCommSlice (R X) (R Y) (λ t → L t .F-hom f) (τ X d) _)
          ∙ substΣ≡ (str T) (R Y) (funExt⁻ (nat α f) d) (τ X d) (τ Y (Δ .F-hom f d))

    connected : Iso (Nat Δ (ΣF T L)) (Σ ⟨ T ⟩ λ t → Nat Δ (L t))
    fun connected α = t₁ α , wedge (cmp α) (λ f → funExt (cmp-nat α f))
    inv connected (t , β) =
      wedge (λ X d → t , at β X d) (λ f → funExt λ d → cong (t ,_) (funExt⁻ (nat β f) d))
    rightInv connected (t , β) = ΣPathP
      ( refl
      , End≡ λ X → funExt λ d →
          cong (λ p → subst (R X) p (at β X d)) (str T _ _ _ refl)
        ∙ transportRefl (at β X d))
    leftInv connected α = End≡ λ X → funExt λ d →
      ΣPathP (sym (τ α X d) , symP (subst-filler (R X) (τ α X d) (snd (at α X d))))
