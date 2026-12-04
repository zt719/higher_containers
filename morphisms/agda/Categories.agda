{-# OPTIONS --cubical #-}

-- The categories the end variables range over:
--
--   FAM I : I → Set       families; initial object, δ i, coproducts δ i + A
--   FUN   : Set → Set     functors, with natural transformations as wedges
--                         ∫_X G X → F X; initial and terminal objects,
--                         coproducts G + F

module Categories where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Sum as ⊎ using (_⊎_ ; inl ; inr)
open import Cubical.Data.Sum.Properties using (isSet⊎)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.Initial
open import Cubical.Categories.Limits.Terminal

open import Ends
open import Shift using (CoprodWith)

open Category hiding (_∘_)
open Functor

------------------------------------------------------------------------
-- Families  I → Set

module _ (I : hSet ℓ-zero) where

  FAM : Category (ℓ-suc ℓ-zero) ℓ-zero
  ob FAM = ⟨ I ⟩ → hSet ℓ-zero
  Hom[_,_] FAM A B = (i : ⟨ I ⟩) → ⟨ A i ⟩ → ⟨ B i ⟩
  id FAM i a = a
  _⋆_ FAM f g i = g i ∘ f i
  ⋆IdL FAM f = refl
  ⋆IdR FAM f = refl
  ⋆Assoc FAM f g h = refl
  isSetHom FAM {y = B} = isSetΠ2 λ i _ → str (B i)

  FAM-initial : Initial FAM
  fst FAM-initial i = ⊥ , isProp→isSet isProp⊥
  snd FAM-initial B = (λ i ()) , λ f → funExt λ i → funExt λ ()

  -- δ i is 1 at i and 0 elsewhere
  δ : ⟨ I ⟩ → ob FAM
  δ i j = (i ≡ j) , isProp→isSet (str I i j)

  -- FAM(δ i , A) ≅ A i
  δ-rep : (i : ⟨ I ⟩) (A : ob FAM) → Iso (FAM [ δ i , A ]) ⟨ A i ⟩
  Iso.fun (δ-rep i A) f = f i refl
  Iso.inv (δ-rep i A) a j p = subst (λ j → ⟨ A j ⟩) p a
  Iso.rightInv (δ-rep i A) a = transportRefl a
  Iso.leftInv (δ-rep i A) f = funExt λ j → funExt λ p →
    J (λ j p → subst (λ j → ⟨ A j ⟩) p (f i refl) ≡ f j p) (transportRefl (f i refl)) p

  -- coproducts δ i + A, with inl the fresh element
  δ+ : (i : ⟨ I ⟩) → CoprodWith FAM (δ i)
  δ+ i = record
    { plus = plus ; inl = λ j → inl ; inr = λ j → inr ; case = λ {A} {Z} → case {A} {Z}
    ; βl = λ f g → refl ; βr = λ f g → refl
    ; uniq = λ h p q → funExt λ j → funExt λ
        { (inl e) → funExt⁻ (funExt⁻ p j) e
        ; (inr a) → funExt⁻ (funExt⁻ q j) a } }
    where
    plus : ob FAM → ob FAM
    plus A j = (i ≡ j) ⊎ ⟨ A j ⟩ , isSet⊎ (isProp→isSet (str I i j)) (str (A j))
    case : ∀ {A Z} → FAM [ δ i , Z ] → FAM [ A , Z ] → FAM [ plus A , Z ]
    case f g j = ⊎.rec (f j) (g j)

------------------------------------------------------------------------
-- Functors  Set → Set, with natural transformations as wedges

Fun : Type₁
Fun = Functor (SET ℓ-zero) (SET ℓ-zero)

FUN : Category (ℓ-suc ℓ-zero) (ℓ-suc ℓ-zero)
ob FUN = Fun
Hom[_,_] FUN = Nat
id FUN = wedge (λ X x → x) (λ f → refl)
_⋆_ FUN α β = wedge (λ X → at β X ∘ at α X)
  (λ {X} {Y} f → cong (_∘ at α X) (nat β f) ∙ cong (at β Y ∘_) (nat α f))
⋆IdL FUN α = End≡ λ X → refl
⋆IdR FUN α = End≡ λ X → refl
⋆Assoc FUN α β γ = End≡ λ X → refl
isSetHom FUN = isSetEnd _

-- constant functors
constF : hSet ℓ-zero → Fun
F-ob (constF A) X = A
F-hom (constF A) f a = a
F-id (constF A) = refl
F-seq (constF A) f g = refl

FUN-initial : Initial FUN
fst FUN-initial = constF (⊥ , isProp→isSet isProp⊥)
snd FUN-initial F = wedge (λ X ()) (λ f → funExt λ ())
                  , λ α → End≡ λ X → funExt λ ()

FUN-terminal : Terminal FUN
fst FUN-terminal = constF (Unit , isSetUnit)
snd FUN-terminal F = wedge (λ X _ → tt) (λ f → refl)
                   , λ α → End≡ λ X → refl

-- coproducts G + F, pointwise
_⊎F_ : Fun → Fun → Fun
F-ob (G ⊎F F) X = (⟨ G .F-ob X ⟩ ⊎ ⟨ F .F-ob X ⟩) , isSet⊎ (str (G .F-ob X)) (str (F .F-ob X))
F-hom (G ⊎F F) f = ⊎.map (G .F-hom f) (F .F-hom f)
F-id (G ⊎F F) = funExt λ
  { (inl g) → cong inl (funExt⁻ (G .F-id) g)
  ; (inr x) → cong inr (funExt⁻ (F .F-id) x) }
F-seq (G ⊎F F) f h = funExt λ
  { (inl g) → cong inl (funExt⁻ (G .F-seq f h) g)
  ; (inr x) → cong inr (funExt⁻ (F .F-seq f h) x) }

G+ : (G : Fun) → CoprodWith FUN G
G+ G = record
  { plus = G ⊎F_
  ; inl = wedge (λ X → inl) (λ f → refl)
  ; inr = wedge (λ X → inr) (λ f → refl)
  ; case = case
  ; βl = λ α β → End≡ λ X → refl
  ; βr = λ α β → End≡ λ X → refl
  ; uniq = λ γ p q → End≡ λ X → funExt λ
      { (inl g) → funExt⁻ (cong (λ δ → at δ X) p) g
      ; (inr x) → funExt⁻ (cong (λ δ → at δ X) q) x } }
  where
  case : ∀ {F Z} → FUN [ G , Z ] → FUN [ F , Z ] → FUN [ G ⊎F F , Z ]
  case α β = wedge (λ X → ⊎.rec (at α X) (at β X))
    (λ f → funExt λ
      { (inl g) → funExt⁻ (nat α f) g
      ; (inr x) → funExt⁻ (nat β f) x })
