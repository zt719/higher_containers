{-# OPTIONS --cubical #-}

-- No fixed points beyond second order (Section "No Fixed-Points Beyond
-- Second Order" of the paper): an operator yielding a fixed point of
-- every higher-order container of kind A ⇒ A is inconsistent.

module Data.HCont.NoGo where

open import Prelude
open import Data.HCont.Base
open import Data.HCont.Correctness

-- The signature of the ordinary W-type, F G ↦ G (F G)

SigWᶜ : HCont (((* ⇒ *) ⇒ *) ⇒ (* ⇒ *) ⇒ *)
SigWᶜ = lam (lam (napp (nvar vz) (napp (nvar (vs vz)) (nvar vz))))

⟦SigWᶜ⟧ : (F : (Type → Type) → Type) (G : Type → Type) → ⟦ SigWᶜ ⟧ F G ≡ G (F G)
⟦SigWᶜ⟧ F G =
  nappL (nvar vz) (napp (nvar (vs vz)) (nvar vz)) γ
  ∙ (λ i → nvarL vz γ i (⟦ napp (nvar (vs vz)) (nvar vz) ⟧nf γ))
  ∙ cong G (nappL (nvar (vs vz)) (nvar vz) γ
            ∙ (λ i → nvarL (vs vz) γ i (nvarL vz γ i)))
  where
  γ = (lift tt , F) , G

transport : {A B : Type} → A ≡ B → A → B
transport p a = transp (λ i → p i) i0 a

module _ (HW : {A : Ty} → HCont (A ⇒ A) → HCont A)
         (HW-fix : {A : Ty} (H : HCont (A ⇒ A)) → napp H (HW H) ≡ HW H) where

  Wᶜ : HCont ((* ⇒ *) ⇒ *)
  Wᶜ = HW SigWᶜ

  W-bad : (Type → Type) → Type
  W-bad = ⟦ Wᶜ ⟧

  -- W-bad is a fixed point of every F : Type → Type
  W-bad-fix : (F : Type → Type) → W-bad F ≡ F (W-bad F)
  W-bad-fix F =
    (λ i → ⟦ HW-fix SigWᶜ (~ i) ⟧ F)
    ∙ (λ i → H⟦napp⟧ SigWᶜ Wᶜ i F)
    ∙ ⟦SigWᶜ⟧ W-bad F

  -- in particular of the negative functor X ↦ X → ⊥
  nogo : ⊥
  nogo = f d d
    where
    D = W-bad (λ X → X → ⊥)
    e : D ≡ (D → ⊥)
    e = W-bad-fix (λ X → X → ⊥)
    f : D → D → ⊥
    f = transport e
    d : D
    d = transport (sym e) (λ d → f d d)
