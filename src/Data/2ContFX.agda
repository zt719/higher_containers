{-# OPTIONS --cubical #-}

-- Second-order containers of kind (* → *) → (* → *), as sums of monomials,
-- and their morphisms as derived via Yoneda.
--
-- Uncurried, such a container is a functor [Set,Set] × Set → Set, i.e. a
-- copresheaf on 𝒞 = [Set,Set] × Set, with representables
--   𝒞 ((G , A) , -) = Nat (G , -) × (A → -).
-- The kind (* → *) → * case (Data.2ContF) is PX = ⊥ everywhere.

module Data.2ContFX where

open import Prelude

------------------------------------------------------------------------
-- Definition
--
--   M (F , X) = (PX → X) × Π (p : P). F (R p (F , X))      monomial
--   H (F , X) = Σ (s : S). M s (F , X)                     sum of monomials

record 2Mon : Type₁
record 2Cont : Type₁

record 2Mon where
  pattern
  inductive
  constructor mon
  field
    PX : Type
    P  : Type
    R  : P → 2Cont

record 2Cont where
  pattern
  inductive
  constructor _◃_
  field
    S : Type
    M : S → 2Mon

open 2Mon
open 2Cont

-- Product of monomials (context extension): concatenate X- and F-positions

_⊗_ : 2Mon → 2Mon → 2Mon
mon X P R ⊗ mon X' P' R' =
  mon (X ⊎ X') (P ⊎ P') λ { (inl p) → R p ; (inr p') → R' p' }

------------------------------------------------------------------------
-- Interpretation

⟦_⟧M : 2Mon → (Type → Type) → Type → Type
⟦_⟧C : 2Cont → (Type → Type) → Type → Type

⟦ mon PX P R ⟧M F X = (PX → X) × ((p : P) → F (⟦ R p ⟧C F X))
⟦ S ◃ M ⟧C F X = Σ[ s ∈ S ] ⟦ M s ⟧M F X

-- Elements of a monomial, without matching on it

module _ (F : Type → Type) {X : Type} where

  xs : (K : 2Mon) → ⟦ K ⟧M F X → PX K → X
  xs (mon _ _ _) (f , _) = f

  fs : (K : 2Mon) → ⟦ K ⟧M F X → (p : P K) → F (⟦ R K p ⟧C F X)
  fs (mon _ _ _) (_ , g) = g

  mk : (K : 2Mon) → (PX K → X) → ((p : P K) → F (⟦ R K p ⟧C F X)) → ⟦ K ⟧M F X
  mk (mon _ _ _) f g = f , g

  mkC : (H : 2Cont) (s : S H) → ⟦ M H s ⟧M F X → ⟦ H ⟧C F X
  mkC (S ◃ M) s m = s , m

pair⊗ : (Γ Δ : 2Mon) {F : Type → Type} {X : Type}
      → ⟦ Γ ⟧M F X → ⟦ Δ ⟧M F X → ⟦ Γ ⊗ Δ ⟧M F X
pair⊗ Γ@(mon _ _ _) Δ@(mon _ _ _) {F} γ δ =
  (λ { (inl x) → xs F Γ γ x ; (inr x') → xs F Δ δ x' }) ,
  (λ { (inl p) → fs F Γ γ p ; (inr p') → fs F Δ δ p' })

------------------------------------------------------------------------
-- Morphisms
--
-- First-order style (shapes forwards, X- and F-positions backwards),
-- plus a recursive component: a morphism between the inner containers in
-- the context of the source monomial. That context is absorbed into the
-- source of the recursive call, using the product of a monomial with a
-- container (Γ ⊗C H ≅ Γ × H):
--
--   Nat (Σ s. M s , J) ≅ (S ◃ M) ⇒ J
--
-- by Yoneda, the X-lemma, the Key Lemma, and the type-theoretic axiom of
-- choice.

infixr 5 _⊗C_
_⊗C_ : 2Mon → 2Cont → 2Cont
Γ ⊗C (S ◃ M) = S ◃ λ s → Γ ⊗ M s

infixr 0 _⇒_
_⇒_ : 2Cont → 2Cont → Type
(S ◃ M) ⇒ (T ◃ N) =
  Σ[ fS ∈ (S → T) ]                                       -- shapes forwards
  Σ[ fX ∈ ((s : S) → PX (N (fS s)) → PX (M s)) ]          -- X-positions backwards
  Σ[ fP ∈ ((s : S) → P  (N (fS s)) → P  (M s)) ]          -- F-positions backwards
  ((s : S) (q : P (N (fS s))) →                           -- recursively, in context M s
    M s ⊗C R (M s) (fP s q) ⇒ R (N (fS s)) q)

------------------------------------------------------------------------
-- Action of morphisms on functors

module _ (F : Type → Type)
         (fmap : {A B : Type} → (A → B) → F A → F B)
         {X : Type} where

  pair⊗C : (Γ : 2Mon) (H : 2Cont) → ⟦ Γ ⟧M F X → ⟦ H ⟧C F X → ⟦ Γ ⊗C H ⟧C F X
  pair⊗C Γ (S ◃ M) γ (s , m) = s , pair⊗ Γ (M s) γ m

  app : (H J : 2Cont) → H ⇒ J → ⟦ H ⟧C F X → ⟦ J ⟧C F X
  app (S ◃ M) (T ◃ N) (fS , fX , fP , fR) (s , m) =
    fS s ,
    mk F (N (fS s))
      (λ x → xs F (M s) m (fX s x))
      (λ q → fmap (λ h → app (M s ⊗C R (M s) (fP s q)) (R (N (fS s)) q) (fR s q)
                             (pair⊗C (M s) (R (M s) (fP s q)) m h))
                  (fs F (M s) m (fP s q)))

  ⟦_⟧⇒ : {H J : 2Cont} → H ⇒ J → ⟦ H ⟧C F X → ⟦ J ⟧C F X
  ⟦_⟧⇒ {H} {J} = app H J
