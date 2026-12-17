{-# OPTIONS --cubical #-}

-- Kinds, contexts and their categories (Section 6.1 of the note).
--
-- A kind is  Ψ ⇒*  for a context Ψ of argument kinds; ∗ = ε ⇒*.
-- Contexts are binary trees, so that the environments of Φ ⊕ Ψ are
-- definitionally pairs of environments.
--
--   ⟦ Ψ ⇒* ⟧T = ⟦ Ψ ⟧C → Set        (functors, natural transformations
--                                      as wedges)
--   ⟦ ε ⟧C     = 1
--   ⟦ [ A ] ⟧C = ⟦ A ⟧T
--   ⟦ Φ ⊕ Ψ ⟧C = ⟦ Φ ⟧C × ⟦ Ψ ⟧C
--
-- So the arity category of Ψ ⇒* is ⟦ Ψ ⟧C, and a variable of kind ∗
-- has arity 1.  All these categories live at levels (1, 1): functors out
-- of a category with objects in Type₁ into Set₀ again form a Type₁.
--
-- Each category has an initial and a terminal object and coproducts,
-- pointwise.

module Kinds where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Sum as ⊎ using (_⊎_ ; inl ; inr)
open import Cubical.Data.Sum.Properties using (isSet⊎)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Constructions.BinProduct using (_×C_ ; _,F_ ; Fst ; Snd)
open import Cubical.Categories.Limits.Initial
open import Cubical.Categories.Limits.Terminal
open import Cubical.Categories.Functors.Constant

open import Ends
open import Shift using (CoprodWith)

open Category hiding (_∘_)
open Functor

ℓ₁ : Level
ℓ₁ = ℓ-suc ℓ-zero

Cat : Type (ℓ-suc ℓ₁)
Cat = Category ℓ₁ ℓ₁

------------------------------------------------------------------------
-- The terminal category

𝟙C : Cat
ob 𝟙C = Unit*
Hom[_,_] 𝟙C _ _ = Unit*
id 𝟙C = tt*
_⋆_ 𝟙C _ _ = tt*
⋆IdL 𝟙C _ = refl
⋆IdR 𝟙C _ = refl
⋆Assoc 𝟙C _ _ _ = refl
isSetHom 𝟙C = isSetUnit*

𝟘 𝟏 : hSet ℓ-zero
𝟘 = ⊥ , isProp→isSet ⊥.isProp⊥
𝟏 = Unit , isSetUnit

------------------------------------------------------------------------
-- Functor categories  C → Set, with natural transformations as wedges

module _ (C : Cat) where

  FUNC : Cat
  ob FUNC = Functor C (SET ℓ-zero)
  Hom[_,_] FUNC = Nat
  id FUNC = wedge (λ X x → x) (λ f → refl)
  _⋆_ FUNC α β = wedge (λ X → at β X ∘ at α X)
    (λ {X} {Y} f → cong (_∘ at α X) (nat β f) ∙ cong (at β Y ∘_) (nat α f))
  ⋆IdL FUNC α = End≡ λ X → refl
  ⋆IdR FUNC α = End≡ λ X → refl
  ⋆Assoc FUNC α β γ = End≡ λ X → refl
  isSetHom FUNC = isSetEnd _

  -- constant functors
  constC : hSet ℓ-zero → Functor C (SET ℓ-zero)
  F-ob (constC A) X = A
  F-hom (constC A) f a = a
  F-id (constC A) = refl
  F-seq (constC A) f g = refl

  FUNC-initial : Initial FUNC
  fst FUNC-initial = constC 𝟘
  snd FUNC-initial F = wedge (λ X ()) (λ f → funExt λ ())
                     , λ α → End≡ λ X → funExt λ ()

  FUNC-terminal : Terminal FUNC
  fst FUNC-terminal = constC 𝟏
  snd FUNC-terminal F = wedge (λ X _ → tt) (λ f → refl)
                      , λ α → End≡ λ X → refl

  -- coproducts, pointwise
  _⊎F_ : ob FUNC → ob FUNC → ob FUNC
  F-ob (G ⊎F F) X = (⟨ G .F-ob X ⟩ ⊎ ⟨ F .F-ob X ⟩) , isSet⊎ (str (G .F-ob X)) (str (F .F-ob X))
  F-hom (G ⊎F F) f = ⊎.map (G .F-hom f) (F .F-hom f)
  F-id (G ⊎F F) = funExt λ
    { (inl g) → cong inl (funExt⁻ (G .F-id) g)
    ; (inr x) → cong inr (funExt⁻ (F .F-id) x) }
  F-seq (G ⊎F F) f h = funExt λ
    { (inl g) → cong inl (funExt⁻ (G .F-seq f h) g)
    ; (inr x) → cong inr (funExt⁻ (F .F-seq f h) x) }

  FUNC-coprod : (G : ob FUNC) → CoprodWith FUNC G
  FUNC-coprod G = record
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
    case : ∀ {F Z} → FUNC [ G , Z ] → FUNC [ F , Z ] → FUNC [ G ⊎F F , Z ]
    case α β = wedge (λ X → ⊎.rec (at α X) (at β X))
      (λ f → funExt λ
        { (inl g) → funExt⁻ (nat α f) g
        ; (inr x) → funExt⁻ (nat β f) x })

------------------------------------------------------------------------
-- Evaluation and currying

module _ {C : Cat} where

  -- (F , c) ↦ F c
  evF : Functor (FUNC C ×C C) (SET ℓ-zero)
  F-ob evF (F , c) = F .F-ob c
  F-hom evF {F , c} {F' , c'} (α , f) x = at α c' (F .F-hom f x)
  F-id evF {F , c} = funExt λ x → funExt⁻ (F .F-id) x
  F-seq evF {F , c} {F' , c'} {F'' , c''} (α , f) (β , g) = funExt λ x →
      cong (λ y → at β c'' (at α c'' y)) (funExt⁻ (F .F-seq f g) x)
    ∙ cong (at β c'') (sym (funExt⁻ (nat α g) (F .F-hom f x)))

module _ {C D : Cat} where

  curryF : Functor (C ×C D) (SET ℓ-zero) → Functor C (FUNC D)
  F-ob (F-ob (curryF F) c) d = F .F-ob (c , d)
  F-hom (F-ob (curryF F) c) g = F .F-hom (C .id {c} , g)
  F-id (F-ob (curryF F) c) = F .F-id
  F-seq (F-ob (curryF F) c) g h =
      cong (F .F-hom) (≡-× (sym (C .⋆IdL (C .id {c}))) refl)
    ∙ F .F-seq (C .id {c} , g) (C .id {c} , h)
  F-hom (curryF F) {c} {c'} f = wedge (λ d → F .F-hom (f , D .id {d}))
    (λ {d} {d'} g →
        sym (F .F-seq (f , D .id {d}) (C .id {c'} , g))
      ∙ cong (F .F-hom) (≡-× (C .⋆IdR f ∙ sym (C .⋆IdL f)) (D .⋆IdL g ∙ sym (D .⋆IdR g)))
      ∙ F .F-seq (C .id {c} , g) (f , D .id {d'}))
  F-id (curryF F) = End≡ λ d → F .F-id
  F-seq (curryF F) f f' = End≡ λ d →
      cong (F .F-hom) (≡-× refl (sym (D .⋆IdL (D .id {d}))))
    ∙ F .F-seq (f , D .id {d}) (f' , D .id {d})

------------------------------------------------------------------------
-- Initial and terminal objects and coproducts in products

module _ {C D : Cat} where

  ×Initial : Initial C → Initial D → Initial (C ×C D)
  fst (×Initial i j) = fst i , fst j
  snd (×Initial i j) (y₁ , y₂) = isContrΣ (snd i y₁) (λ _ → snd j y₂)

  ×Terminal : Terminal C → Terminal D → Terminal (C ×C D)
  fst (×Terminal i j) = fst i , fst j
  snd (×Terminal i j) (y₁ , y₂) = isContrΣ (snd i y₁) (λ _ → snd j y₂)

  ×Coprod : {c : C .ob} {d : D .ob}
          → CoprodWith C c → CoprodWith D d → CoprodWith (C ×C D) (c , d)
  ×Coprod +c +d = record
    { plus = λ (x , y) → C+.plus x , D+.plus y
    ; inl = C+.inl , D+.inl
    ; inr = C+.inr , D+.inr
    ; case = λ (f₁ , f₂) (g₁ , g₂) → C+.case f₁ g₁ , D+.case f₂ g₂
    ; βl = λ (f₁ , f₂) (g₁ , g₂) → ≡-× (C+.βl f₁ g₁) (D+.βl f₂ g₂)
    ; βr = λ (f₁ , f₂) (g₁ , g₂) → ≡-× (C+.βr f₁ g₁) (D+.βr f₂ g₂)
    ; uniq = λ (h₁ , h₂) p q →
        ≡-× (C+.uniq h₁ (cong fst p) (cong fst q)) (D+.uniq h₂ (cong snd p) (cong snd q)) }
    where
    module C+ = CoprodWith +c
    module D+ = CoprodWith +d

𝟙C-initial : Initial 𝟙C
𝟙C-initial = tt* , λ _ → tt* , λ _ → refl

𝟙C-terminal : Terminal 𝟙C
𝟙C-terminal = tt* , λ _ → tt* , λ _ → refl

𝟙C-coprod : (c : Unit*) → CoprodWith 𝟙C c
𝟙C-coprod c = record
  { plus = λ _ → tt* ; inl = tt* ; inr = tt* ; case = λ _ _ → tt*
  ; βl = λ _ _ → refl ; βr = λ _ _ → refl ; uniq = λ _ _ _ → refl }

------------------------------------------------------------------------
-- Kinds and contexts

data Ty : Type
data Ctx : Type

infix 6 _⇒*
data Ty where
  _⇒* : Ctx → Ty

infixl 5 _⊕_
data Ctx where
  ε   : Ctx
  [_] : Ty → Ctx
  _⊕_ : Ctx → Ctx → Ctx

∗ : Ty
∗ = ε ⇒*

args : Ty → Ctx
args (Ψ ⇒*) = Ψ

-- variables
infix 4 _∈_
data _∈_ (A : Ty) : Ctx → Type where
  here  : A ∈ [ A ]
  left  : ∀ {Φ Ψ} → A ∈ Φ → A ∈ Φ ⊕ Ψ
  right : ∀ {Φ Ψ} → A ∈ Ψ → A ∈ Φ ⊕ Ψ

------------------------------------------------------------------------
-- Semantics

⟦_⟧T : Ty → Cat
⟦_⟧C : Ctx → Cat
⟦ Ψ ⇒* ⟧T = FUNC ⟦ Ψ ⟧C
⟦ ε ⟧C = 𝟙C
⟦ [ A ] ⟧C = ⟦ A ⟧T
⟦ Φ ⊕ Ψ ⟧C = ⟦ Φ ⟧C ×C ⟦ Ψ ⟧C

-- environments
Env : Ctx → Type ℓ₁
Env Φ = ⟦ Φ ⟧C .ob

-- the value of a variable
proj : ∀ {A Φ} → A ∈ Φ → Functor ⟦ Φ ⟧C ⟦ A ⟧T
proj here = Id
proj (left {Φ} {Ψ} x) = proj x ∘F Fst ⟦ Φ ⟧C ⟦ Ψ ⟧C
proj (right {Φ} {Ψ} x) = proj x ∘F Snd ⟦ Φ ⟧C ⟦ Ψ ⟧C

-- tuples: a functor into ⟦ Ψ ⟧C from one functor per variable of Ψ
tupleF : {C : Cat} (Ψ : Ctx)
       → (∀ {Ψ'} → Ψ' ⇒* ∈ Ψ → Functor C (FUNC ⟦ Ψ' ⟧C)) → Functor C ⟦ Ψ ⟧C
tupleF {C} ε f = Constant C 𝟙C tt*
tupleF {C} [ Ψ' ⇒* ] f = f {Ψ'} here
tupleF {C} (Ψ ⊕ Ψ') f =
  _,F_ {C = C} {D = ⟦ Ψ ⟧C} {E = ⟦ Ψ' ⟧C}
    (tupleF {C} Ψ (λ {Ψ''} x → f {Ψ''} (left x)))
    (tupleF {C} Ψ' (λ {Ψ''} x → f {Ψ''} (right x)))

------------------------------------------------------------------------
-- Initial and terminal objects and coproducts

initialT : (A : Ty) → Initial ⟦ A ⟧T
initialC : (Φ : Ctx) → Initial ⟦ Φ ⟧C
initialT (Ψ ⇒*) = FUNC-initial ⟦ Ψ ⟧C
initialC ε = 𝟙C-initial
initialC [ A ] = initialT A
initialC (Φ ⊕ Ψ) = ×Initial {⟦ Φ ⟧C} {⟦ Ψ ⟧C} (initialC Φ) (initialC Ψ)

terminalT : (A : Ty) → Terminal ⟦ A ⟧T
terminalC : (Φ : Ctx) → Terminal ⟦ Φ ⟧C
terminalT (Ψ ⇒*) = FUNC-terminal ⟦ Ψ ⟧C
terminalC ε = 𝟙C-terminal
terminalC [ A ] = terminalT A
terminalC (Φ ⊕ Ψ) = ×Terminal {⟦ Φ ⟧C} {⟦ Ψ ⟧C} (terminalC Φ) (terminalC Ψ)

coprodT : (A : Ty) (c : ⟦ A ⟧T .ob) → CoprodWith ⟦ A ⟧T c
coprodC : (Φ : Ctx) (c : Env Φ) → CoprodWith ⟦ Φ ⟧C c
coprodT (Ψ ⇒*) = FUNC-coprod ⟦ Ψ ⟧C
coprodC ε = 𝟙C-coprod
coprodC [ A ] = coprodT A
coprodC (Φ ⊕ Ψ) (c , d) = ×Coprod {⟦ Φ ⟧C} {⟦ Ψ ⟧C} (coprodC Φ c) (coprodC Ψ d)

-- the initial and terminal environments: every variable is 0, resp. 1
0E 1E : (Φ : Ctx) → Env Φ
0E Φ = fst (initialC Φ)
1E Φ = fst (terminalC Φ)

proj-0E : ∀ {Ψ Φ} (x : Ψ ⇒* ∈ Φ) → proj x .F-ob (0E Φ) ≡ constC ⟦ Ψ ⟧C 𝟘
proj-0E here = refl
proj-0E (left x) = proj-0E x
proj-0E (right x) = proj-0E x

proj-1E : ∀ {Ψ Φ} (x : Ψ ⇒* ∈ Φ) → proj x .F-ob (1E Φ) ≡ constC ⟦ Ψ ⟧C 𝟏
proj-1E here = refl
proj-1E (left x) = proj-1E x
proj-1E (right x) = proj-1E x
