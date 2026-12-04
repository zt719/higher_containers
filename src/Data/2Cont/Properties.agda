{-# OPTIONS --cubical #-}

module Data.2Cont.Properties where

open import Prelude
open import Data.Cont
open import Data.2Cont.Base
open import Data.2Cont.Morphism

private
  variable
    H J K L : 2Cont

------------------------------------------------------------------------
-- Category laws: 2Cont is a (wild) category with objects 2Cont,
-- morphisms _→²ᶜ_, identity id²ᶜ and composition _∘²ᶜ_.

∘²ᶜ-idl : (α : H →²ᶜ J) → id²ᶜ J ∘²ᶜ α ≡ α
∘²ᶜ-idl {J = T ◃ QX + QF + LF} (αS ◃ αPX + αPF + αRF) i =
  αS ◃ αPX + αPF + λ s qF → ∘²ᶜ-idl (αRF s qF) i

∘²ᶜ-idr : (α : H →²ᶜ J) → α ∘²ᶜ id²ᶜ H ≡ α
∘²ᶜ-idr {H = S ◃ PX + PF + RF} (αS ◃ αPX + αPF + αRF) i =
  αS ◃ αPX + αPF + λ s qF → ∘²ᶜ-idr (αRF s qF) i

∘²ᶜ-assoc : (γ : K →²ᶜ L) (β : J →²ᶜ K) (α : H →²ᶜ J)
          → (γ ∘²ᶜ β) ∘²ᶜ α ≡ γ ∘²ᶜ (β ∘²ᶜ α)
∘²ᶜ-assoc (γS ◃ γPX + γPF + γRF) (βS ◃ βPX + βPF + βRF) (αS ◃ αPX + αPF + αRF) i =
  (γS ∘ βS ∘ αS)
  ◃ (λ s → αPX s ∘ βPX (αS s) ∘ γPX (βS (αS s)))
  + (λ s → αPF s ∘ βPF (αS s) ∘ γPF (βS (αS s)))
  + λ s rF → ∘²ᶜ-assoc (γRF (βS (αS s)) rF)
                       (βRF (αS s) (γPF (βS (αS s)) rF))
                       (αRF s (βPF (αS s) (γPF (βS (αS s)) rF))) i
