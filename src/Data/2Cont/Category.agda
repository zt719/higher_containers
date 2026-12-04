{-# OPTIONS --cubical #-}

module Data.2Cont.Category where

open import Prelude
open import Data.2Cont.Base hiding (_+_+_)
open import Data.2Cont.Morphism

------------------------------------------------------------------------
-- Renamings
--
-- Morphisms that ignore the surrounding monomial. They are only used
-- to define identity and composition.

infixr 0 _→ʳ_
record _→ʳ_ (H J : 2Cont) : Type where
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
    fRF : (s : S) (qF : PF (N (fS s))) → RF (M s) (fPF s qF) →ʳ RF (N (fS s)) qF

idʳ : {H : 2Cont} → H →ʳ H
idʳ {S ◃ M} =
  id ◃ (λ s → id) + (λ s → id) + λ s pF → idʳ {2Mon.RF (M s) pF}

infixr 9 _∘ʳ_
_∘ʳ_ : {H J K : 2Cont} → J →ʳ K → H →ʳ J → H →ʳ K
(μS ◃ μPX + μPF + μRF) ∘ʳ (νS ◃ νPX + νPF + νRF)
  = (μS ∘ νS)
  ◃ (λ s → νPX s ∘ μPX (νS s))
  + (λ s → νPF s ∘ μPF (νS s))
  + λ s vF → μRF (νS s) vF ∘ʳ νRF s (μPF (νS s) vF)

-- A monomial viewed as a second-order container with a single shape.

⌜_⌝ : 2Mon → 2Cont
⌜ M ⌝ = ⊤ ◃ λ _ → M

π₁ʳ : {M : 2Mon} {K : 2Cont} → M ⋉ K →ʳ ⌜ M ⌝
π₁ʳ = (λ _ → tt) ◃ (λ _ → inj₁) + (λ _ → inj₁) + λ _ _ → idʳ

π₂ʳ : {M : 2Mon} {K : 2Cont} → M ⋉ K →ʳ K
π₂ʳ = id ◃ (λ _ → inj₂) + (λ _ → inj₂) + λ _ _ → idʳ

infixl 6 _∣ʳ_
_∣ʳ_ : {H J : 2Cont} (ν : H →ʳ J) (s : 2Cont.S H) → ⌜ 2Cont.M H s ⌝ →ʳ ⌜ 2Cont.M J (_→ʳ_.fS ν s) ⌝
(νS ◃ νPX + νPF + νRF) ∣ʳ s =
  id ◃ (λ _ → νPX s) + (λ _ → νPF s) + λ _ → νRF s

module _ {M M' : 2Mon} {K K' : 2Cont} where
  infixr 5 _⋉ʳ_
  _⋉ʳ_ : ⌜ M ⌝ →ʳ ⌜ M' ⌝ → K →ʳ K' → M ⋉ K →ʳ M' ⋉ K'
  (νS ◃ νPX + νPF + νRF) ⋉ʳ (μS ◃ μPX + μPF + μRF)
    = μS
    ◃ (λ t → λ { (inj₁ p) → inj₁ (νPX tt p) ; (inj₂ q) → inj₂ (μPX t q) })
    + (λ t → λ { (inj₁ p) → inj₁ (νPF tt p) ; (inj₂ q) → inj₂ (μPF t q) })
    + λ t → λ { (inj₁ p) → νRF tt p ; (inj₂ q) → μRF t q }

------------------------------------------------------------------------
-- Operations on morphisms

-- Renaming the domain and the codomain

infixl 9 _◂_
_◂_ : {H' H J : 2Cont} → H →²ᶜ J → H' →ʳ H → H' →²ᶜ J
(αS ◃ αPX + αPF + αRF) ◂ ν@(νS ◃ νPX + νPF + νRF)
  = (αS ∘ νS)
  ◃ (λ s → νPX s ∘ αPX (νS s))
  + (λ s → νPF s ∘ αPF (νS s))
  + λ s qF → αRF (νS s) qF ◂ (ν ∣ʳ s ⋉ʳ νRF s (αPF (νS s) qF))

infixr 9 _▸_
_▸_ : {H J J' : 2Cont} → J →ʳ J' → H →²ᶜ J → H →²ᶜ J'
(νS ◃ νPX + νPF + νRF) ▸ (αS ◃ αPX + αPF + αRF)
  = (νS ∘ αS)
  ◃ (λ s → αPX s ∘ νPX (αS s))
  + (λ s → αPF s ∘ νPF (αS s))
  + λ s qF → νRF (αS s) qF ▸ αRF s (νPF (αS s) qF)

-- Renamings are morphisms

ren : {J H : 2Cont} → H →ʳ J → H →²ᶜ J
ren {T ◃ N} (νS ◃ νPX + νPF + νRF)
  = νS ◃ νPX + νPF + λ s qF → ren {2Mon.RF (N (νS s)) qF} (νRF s qF ∘ʳ π₂ʳ)

-- Pairing

module _ {H : 2Cont} {M : 2Mon} {K : 2Cont} where
  ⟨_,_⟩ : H →²ᶜ ⌜ M ⌝ → H →²ᶜ K → H →²ᶜ M ⋉ K
  ⟨ αS ◃ αPX + αPF + αRF , βS ◃ βPX + βPF + βRF ⟩
    = βS
    ◃ (λ s → λ { (inj₁ q) → αPX s q ; (inj₂ v) → βPX s v })
    + (λ s → λ { (inj₁ q) → αPF s q ; (inj₂ v) → βPF s v })
    + λ s → λ { (inj₁ q) → αRF s q ; (inj₂ v) → βRF s v }

-- Restriction to a shape

infixl 6 _∣²ᶜ_
_∣²ᶜ_ : {H J : 2Cont} (α : H →²ᶜ J) (s : 2Cont.S H) → ⌜ 2Cont.M H s ⌝ →²ᶜ ⌜ 2Cont.M J (_→²ᶜ_.fS α s) ⌝
(αS ◃ αPX + αPF + αRF) ∣²ᶜ s =
  id ◃ (λ _ → αPX s) + (λ _ → αPF s) + λ _ → αRF s

------------------------------------------------------------------------
-- Identity and composition

id²ᶜ : {H : 2Cont} → H →²ᶜ H
id²ᶜ = ren idʳ

-- Going under F, β's inner morphism refers to the monomial of J and
-- the inner polynomial of J; both are substituted using α.

infixr 9 _∘²ᶜ_
_∘²ᶜ_ : {H J K : 2Cont} → J →²ᶜ K → H →²ᶜ J → H →²ᶜ K
(βS ◃ βPX + βPF + βRF) ∘²ᶜ α@(αS ◃ αPX + αPF + αRF)
  = (βS ∘ αS)
  ◃ (λ s → αPX s ∘ βPX (αS s))
  + (λ s → αPF s ∘ βPF (αS s))
  + λ s vF → βRF (αS s) vF ∘²ᶜ ⟨ (α ∣²ᶜ s) ◂ π₁ʳ , αRF s (βPF (αS s) vF) ⟩

------------------------------------------------------------------------
-- Category laws

private
  open module R {H J} = _→ʳ_ {H} {J} using () renaming
    (fPX to rPX; fPF to rPF; fRF to rRF)
  open module M {H J} = _→²ᶜ_ {H} {J} using () renaming
    (fPX to mPX; fPF to mPF; fRF to mRF)

  variable
    H H' H'' J J' J'' K K' L : 2Cont
    M M' M'' N N' : 2Mon

  -- Renamings form a category

  lunitʳ : (ν : H →ʳ J) → idʳ ∘ʳ ν ≡ ν
  lunitʳ {J = _ ◃ _} (νS ◃ νPX + νPF + νRF) i =
    νS ◃ νPX + νPF + λ s q → lunitʳ (νRF s q) i

  runitʳ : (ν : H →ʳ J) → ν ∘ʳ idʳ ≡ ν
  runitʳ {H = _ ◃ _} (νS ◃ νPX + νPF + νRF) i =
    νS ◃ νPX + νPF + λ s q → runitʳ (νRF s q) i

  assocʳ : (ξ : J →ʳ K) (μ : H →ʳ J) (ν : H' →ʳ H) → (ξ ∘ʳ μ) ∘ʳ ν ≡ ξ ∘ʳ (μ ∘ʳ ν)
  assocʳ (ξS ◃ ξPX + ξPF + ξRF) (μS ◃ μPX + μPF + μRF) (νS ◃ νPX + νPF + νRF) i
    = (ξS ∘ μS ∘ νS)
    ◃ (λ s → νPX s ∘ μPX (νS s) ∘ ξPX (μS (νS s)))
    + (λ s → νPF s ∘ μPF (νS s) ∘ ξPF (μS (νS s)))
    + λ s q → assocʳ (ξRF (μS (νS s)) q) (μRF (νS s) (ξPF (μS (νS s)) q))
                (νRF s (μPF (νS s) (ξPF (μS (νS s)) q))) i

  π₁ʳ-⋉ʳ : (ν : ⌜ M ⌝ →ʳ ⌜ M' ⌝) (μ : K →ʳ K') → π₁ʳ ∘ʳ (ν ⋉ʳ μ) ≡ ν ∘ʳ π₁ʳ
  π₁ʳ-⋉ʳ (νS ◃ νPX + νPF + νRF) (μS ◃ μPX + μPF + μRF) i
    = (λ _ → tt)
    ◃ (λ t p → inj₁ (νPX tt p))
    + (λ t p → inj₁ (νPF tt p))
    + λ t p → (lunitʳ (νRF tt p) ∙ sym (runitʳ (νRF tt p))) i

  π₂ʳ-⋉ʳ : (ν : ⌜ M ⌝ →ʳ ⌜ M' ⌝) (μ : K →ʳ K') → π₂ʳ ∘ʳ (ν ⋉ʳ μ) ≡ μ ∘ʳ π₂ʳ
  π₂ʳ-⋉ʳ (νS ◃ νPX + νPF + νRF) (μS ◃ μPX + μPF + μRF) i
    = μS
    ◃ (λ t p → inj₂ (μPX t p))
    + (λ t p → inj₂ (μPF t p))
    + λ t p → (lunitʳ (μRF t p) ∙ sym (runitʳ (μRF t p))) i

  ⋉ʳ-∘ʳ : {M M' M'' : 2Mon} {K K' L : 2Cont}
          (μ : ⌜ M' ⌝ →ʳ ⌜ M'' ⌝) (ν : ⌜ M ⌝ →ʳ ⌜ M' ⌝) (μ' : K' →ʳ L) (ν' : K →ʳ K')
        → (μ ⋉ʳ μ') ∘ʳ (ν ⋉ʳ ν') ≡ (μ ∘ʳ ν) ⋉ʳ (μ' ∘ʳ ν')
  ⋉ʳ-∘ʳ {M} {M'} {M''} {K} {K'} {L} μ@(μS ◃ μPX + μPF + μRF) ν@(νS ◃ νPX + νPF + νRF)
        μ'@(μS' ◃ μPX' + μPF' + μRF') ν'@(νS' ◃ νPX' + νPF' + νRF') i
    = (λ t → μS' (νS' t))
    ◃ px i + pf i + rf i
    where
    lhs = (μ ⋉ʳ μ') ∘ʳ (ν ⋉ʳ ν')
    rhs = (μ ∘ʳ ν) ⋉ʳ (μ' ∘ʳ ν')
    px : rPX lhs ≡ rPX rhs
    px i _ (inj₁ p) = inj₁ (νPX _ (μPX _ p))
    px i _ (inj₂ p) = inj₂ (νPX' _ (μPX' _ p))
    pf : rPF lhs ≡ rPF rhs
    pf i _ (inj₁ p) = inj₁ (νPF _ (μPF _ p))
    pf i _ (inj₂ p) = inj₂ (νPF' _ (μPF' _ p))
    rf : PathP (λ i → (t : 2Cont.S (M ⋉ K)) (q : 2Mon.PF (2Cont.M (M'' ⋉ L) (_→ʳ_.fS lhs t)))
                        → 2Mon.RF (2Cont.M (M ⋉ K) t) (pf i t q) →ʳ 2Mon.RF (2Cont.M (M'' ⋉ L) _) q) (rRF lhs) (rRF rhs)
    rf i t (inj₁ p) = μRF tt p ∘ʳ νRF tt (μPF tt p)
    rf i t (inj₂ p) = μRF' (νS' t) p ∘ʳ νRF' t (μPF' (νS' t) p)

  -- Actions of renamings

  ◂-∘ʳ : (α : H →²ᶜ J) (μ : H' →ʳ H) (ν : H'' →ʳ H') → α ◂ (μ ∘ʳ ν) ≡ α ◂ μ ◂ ν
  ◂-∘ʳ (αS ◃ αPX + αPF + αRF) μ@(μS ◃ μPX + μPF + μRF) ν@(νS ◃ νPX + νPF + νRF) i
    = (αS ∘ μS ∘ νS)
    ◃ (λ s → νPX s ∘ μPX (νS s) ∘ αPX (μS (νS s)))
    + (λ s → νPF s ∘ μPF (νS s) ∘ αPF (μS (νS s)))
    + λ s q → let α' = αRF (μS (νS s)) q
                  μ₁ = μ ∣ʳ νS s ; μ₂ = μRF (νS s) (αPF (μS (νS s)) q)
                  ν₁ = ν ∣ʳ s    ; ν₂ = νRF s (μPF (νS s) (αPF (μS (νS s)) q))
      in ((λ j → α' ◂ sym (⋉ʳ-∘ʳ μ₁ ν₁ μ₂ ν₂) j) ∙ ◂-∘ʳ α' (μ₁ ⋉ʳ μ₂) (ν₁ ⋉ʳ ν₂)) i

  ▸-id : (c : H →²ᶜ J) → idʳ ▸ c ≡ c
  ▸-id {J = _ ◃ _} (cS ◃ cPX + cPF + cRF) i =
    cS ◃ cPX + cPF + λ s q → ▸-id (cRF s q) i

  ▸-∘ʳ : (μ : J' →ʳ J'') (ν : J →ʳ J') (c : H →²ᶜ J) → (μ ∘ʳ ν) ▸ c ≡ μ ▸ ν ▸ c
  ▸-∘ʳ (μS ◃ μPX + μPF + μRF) (νS ◃ νPX + νPF + νRF) (cS ◃ cPX + cPF + cRF) i
    = (μS ∘ νS ∘ cS)
    ◃ (λ s → cPX s ∘ νPX (cS s) ∘ μPX (νS (cS s)))
    + (λ s → cPF s ∘ νPF (cS s) ∘ μPF (νS (cS s)))
    + λ s q → ▸-∘ʳ (μRF (νS (cS s)) q) (νRF (cS s) (μPF (νS (cS s)) q)) (cRF s _) i

  ▸-◂ : (ν : J →ʳ J') (c : H →²ᶜ J) (μ : H' →ʳ H) → (ν ▸ c) ◂ μ ≡ ν ▸ (c ◂ μ)
  ▸-◂ (νS ◃ νPX + νPF + νRF) (cS ◃ cPX + cPF + cRF) μ@(μS ◃ μPX + μPF + μRF) i
    = (νS ∘ cS ∘ μS)
    ◃ (λ s → μPX s ∘ cPX (μS s) ∘ νPX (cS (μS s)))
    + (λ s → μPF s ∘ cPF (μS s) ∘ νPF (cS (μS s)))
    + λ s q → ▸-◂ (νRF (cS (μS s)) q) (cRF (μS s) (νPF (cS (μS s)) q))
                (μ ∣ʳ s ⋉ʳ μRF s (cPF (μS s) (νPF (cS (μS s)) q))) i

  -- Pairing

  π₁-β : (x : H →²ᶜ ⌜ M ⌝) (y : H →²ᶜ K) → π₁ʳ ▸ ⟨ x , y ⟩ ≡ x
  π₁-β (xS ◃ xPX + xPF + xRF) (_ ◃ _ + _ + _) i =
    xS ◃ xPX + xPF + λ s q → ▸-id (xRF s q) i

  π₂-β : (x : H →²ᶜ ⌜ M ⌝) (y : H →²ᶜ K) → π₂ʳ ▸ ⟨ x , y ⟩ ≡ y
  π₂-β (_ ◃ _ + _ + _) (yS ◃ yPX + yPF + yRF) i =
    yS ◃ yPX + yPF + λ s q → ▸-id (yRF s q) i

  ⟨⟩-◂ : {H : 2Cont} {M : 2Mon} {K H' : 2Cont} (x : H →²ᶜ ⌜ M ⌝) (y : H →²ᶜ K) (ν : H' →ʳ H)
       → ⟨ x , y ⟩ ◂ ν ≡ ⟨ x ◂ ν , y ◂ ν ⟩
  ⟨⟩-◂ {H} {M} {K} {H'} x@(xS ◃ xPX + xPF + xRF) y@(yS ◃ yPX + yPF + yRF) ν@(νS ◃ νPX + νPF + νRF) i
    = (λ s → yS (νS s)) ◃ px i + pf i + rf i
    where
    lhs = ⟨ x , y ⟩ ◂ ν
    rhs = ⟨ x ◂ ν , y ◂ ν ⟩
    px : mPX lhs ≡ mPX rhs
    px i s (inj₁ q) = νPX s (xPX (νS s) q)
    px i s (inj₂ q) = νPX s (yPX (νS s) q)
    pf : mPF lhs ≡ mPF rhs
    pf i s (inj₁ q) = νPF s (xPF (νS s) q)
    pf i s (inj₂ q) = νPF s (yPF (νS s) q)
    rf : PathP (λ i → (s : 2Cont.S H') (q : _) → 2Cont.M H' s ⋉ 2Mon.RF (2Cont.M H' s) (pf i s q) →²ᶜ 2Mon.RF (2Cont.M (M ⋉ K) (yS (νS s))) q)
               (mRF lhs) (mRF rhs)
    rf i s (inj₁ q) = xRF (νS s) q ◂ (ν ∣ʳ s ⋉ʳ νRF s (xPF (νS s) q))
    rf i s (inj₂ q) = yRF (νS s) q ◂ (ν ∣ʳ s ⋉ʳ νRF s (yPF (νS s) q))

  ⋉ʳ-▸ : {M M' : 2Mon} {K K' H : 2Cont} (ν : ⌜ M ⌝ →ʳ ⌜ M' ⌝) (μ : K →ʳ K') (x : H →²ᶜ ⌜ M ⌝) (y : H →²ᶜ K)
       → (ν ⋉ʳ μ) ▸ ⟨ x , y ⟩ ≡ ⟨ ν ▸ x , μ ▸ y ⟩
  ⋉ʳ-▸ {M} {M'} {K} {K'} {H} ν@(νS ◃ νPX + νPF + νRF) μ@(μS ◃ μPX + μPF + μRF)
       x@(xS ◃ xPX + xPF + xRF) y@(yS ◃ yPX + yPF + yRF) i
    = (λ s → μS (yS s)) ◃ px i + pf i + rf i
    where
    lhs = (ν ⋉ʳ μ) ▸ ⟨ x , y ⟩
    rhs = ⟨ ν ▸ x , μ ▸ y ⟩
    px : mPX lhs ≡ mPX rhs
    px i s (inj₁ q) = xPX s (νPX _ q)
    px i s (inj₂ q) = yPX s (μPX (yS s) q)
    pf : mPF lhs ≡ mPF rhs
    pf i s (inj₁ q) = xPF s (νPF _ q)
    pf i s (inj₂ q) = yPF s (μPF (yS s) q)
    rf : PathP (λ i → (s : 2Cont.S H) (q : _) → 2Cont.M H s ⋉ 2Mon.RF (2Cont.M H s) (pf i s q) →²ᶜ 2Mon.RF (2Cont.M (M' ⋉ K') (μS (yS s))) q)
               (mRF lhs) (mRF rhs)
    rf i s (inj₁ q) = νRF _ q ▸ xRF s (νPF _ q)
    rf i s (inj₂ q) = μRF (yS s) q ▸ yRF s (μPF (yS s) q)

  -- The substitution used in composition

  sub : ⌜ M ⌝ →²ᶜ ⌜ N ⌝ → M ⋉ K →²ᶜ L → M ⋉ K →²ᶜ N ⋉ L
  sub x y = ⟨ x ◂ π₁ʳ , y ⟩

  sub-◂ : (x : ⌜ M ⌝ →²ᶜ ⌜ N ⌝) (y : M ⋉ K →²ᶜ L) (ν : ⌜ M' ⌝ →ʳ ⌜ M ⌝) (μ : K' →ʳ K)
        → sub x y ◂ (ν ⋉ʳ μ) ≡ sub (x ◂ ν) (y ◂ (ν ⋉ʳ μ))
  sub-◂ x y ν μ =
      ⟨⟩-◂ (x ◂ π₁ʳ) y (ν ⋉ʳ μ)
    ∙ cong (λ z → ⟨ z , y ◂ (ν ⋉ʳ μ) ⟩)
        ( sym (◂-∘ʳ x π₁ʳ (ν ⋉ʳ μ))
        ∙ cong (x ◂_) (π₁ʳ-⋉ʳ ν μ)
        ∙ ◂-∘ʳ x ν π₁ʳ)

  ▸-sub : (ν : ⌜ N ⌝ →ʳ ⌜ N' ⌝) (μ : L →ʳ K') (x : ⌜ M ⌝ →²ᶜ ⌜ N ⌝) (y : M ⋉ K →²ᶜ L)
        → (ν ⋉ʳ μ) ▸ sub x y ≡ sub (ν ▸ x) (μ ▸ y)
  ▸-sub ν μ x y =
      ⋉ʳ-▸ ν μ (x ◂ π₁ʳ) y
    ∙ cong (λ z → ⟨ z , μ ▸ y ⟩) (sym (▸-◂ ν x π₁ʳ))

  -- Composition and renamings

  ◂-∘ : (β : J' →²ᶜ K) (ν : J →ʳ J') (c : H →²ᶜ J) → (β ◂ ν) ∘²ᶜ c ≡ β ∘²ᶜ (ν ▸ c)
  ◂-∘ (βS ◃ βPX + βPF + βRF) ν@(νS ◃ νPX + νPF + νRF) c@(cS ◃ cPX + cPF + cRF) i
    = (βS ∘ νS ∘ cS)
    ◃ (λ s → cPX s ∘ νPX (cS s) ∘ βPX (νS (cS s)))
    + (λ s → cPF s ∘ νPF (cS s) ∘ βPF (νS (cS s)))
    + λ s q → let β' = βRF (νS (cS s)) q ; qF = βPF (νS (cS s)) q in
      ( ◂-∘ β' (ν ∣ʳ cS s ⋉ʳ νRF (cS s) qF) (sub (c ∣²ᶜ s) (cRF s (νPF (cS s) qF)))
      ∙ cong (β' ∘²ᶜ_) (▸-sub (ν ∣ʳ cS s) (νRF (cS s) qF) (c ∣²ᶜ s) (cRF s (νPF (cS s) qF)))) i

  ∘-◂ : (β : J →²ᶜ K) (α : H →²ᶜ J) (ν : H' →ʳ H) → (β ∘²ᶜ α) ◂ ν ≡ β ∘²ᶜ (α ◂ ν)
  ∘-◂ (βS ◃ βPX + βPF + βRF) α@(αS ◃ αPX + αPF + αRF) ν@(νS ◃ νPX + νPF + νRF) i
    = (βS ∘ αS ∘ νS)
    ◃ (λ s → νPX s ∘ αPX (νS s) ∘ βPX (αS (νS s)))
    + (λ s → νPF s ∘ αPF (νS s) ∘ βPF (αS (νS s)))
    + λ s q → let β' = βRF (αS (νS s)) q ; qF = βPF (αS (νS s)) q in
      ( ∘-◂ β' (sub (α ∣²ᶜ νS s) (αRF (νS s) qF)) (ν ∣ʳ s ⋉ʳ νRF s (αPF (νS s) qF))
      ∙ cong (β' ∘²ᶜ_) (sub-◂ (α ∣²ᶜ νS s) (αRF (νS s) qF) (ν ∣ʳ s) (νRF s (αPF (νS s) qF)))) i

  ren-∘ : {J K H : 2Cont} (ν : J →ʳ K) (c : H →²ᶜ J) → ren ν ∘²ᶜ c ≡ ν ▸ c
  ren-∘ {K = T ◃ N} ν@(νS ◃ νPX + νPF + νRF) c@(cS ◃ cPX + cPF + cRF) i
    = (νS ∘ cS)
    ◃ (λ s → cPX s ∘ νPX (cS s))
    + (λ s → cPF s ∘ νPF (cS s))
    + λ s q → let ν' = νRF (cS s) q ; c' = sub (c ∣²ᶜ s) (cRF s (νPF (cS s) q)) in
      ( ren-∘ {K = 2Mon.RF (N (νS (cS s))) q} (ν' ∘ʳ π₂ʳ) c'
      ∙ ▸-∘ʳ ν' π₂ʳ c'
      ∙ cong (ν' ▸_) (π₂-β ((c ∣²ᶜ s) ◂ π₁ʳ) (cRF s (νPF (cS s) q)))) i

  ren-◂ : {H J H' : 2Cont} (ν : H →ʳ J) (μ : H' →ʳ H) → ren ν ◂ μ ≡ ren (ν ∘ʳ μ)
  ren-◂ {J = T ◃ N} ν@(νS ◃ νPX + νPF + νRF) μ@(μS ◃ μPX + μPF + μRF) i
    = (νS ∘ μS)
    ◃ (λ s → μPX s ∘ νPX (μS s))
    + (λ s → μPF s ∘ νPF (μS s))
    + λ s q → let ν' = νRF (μS s) q ; μ₁ = μ ∣ʳ s ; μ₂ = μRF s (νPF (μS s) q) in
      ( ren-◂ {J = 2Mon.RF (N (νS (μS s))) q} (ν' ∘ʳ π₂ʳ) (μ₁ ⋉ʳ μ₂)
      ∙ cong ren (assocʳ ν' π₂ʳ (μ₁ ⋉ʳ μ₂) ∙ cong (ν' ∘ʳ_) (π₂ʳ-⋉ʳ μ₁ μ₂)
                  ∙ sym (assocʳ ν' μ₂ π₂ʳ))) i

  ren-⟨⟩ : {M : 2Mon} {K : 2Cont} → ⟨ ren (π₁ʳ {M} {K}) , ren π₂ʳ ⟩ ≡ id²ᶜ
  ren-⟨⟩ {M} {K@(_ ◃ _)} i = id ◃ px i + pf i + rf i
    where
    lhs = ⟨ ren (π₁ʳ {M} {K}) , ren π₂ʳ ⟩
    rhs = id²ᶜ {M ⋉ K}
    px : mPX lhs ≡ mPX rhs
    px i t (inj₁ q) = inj₁ q
    px i t (inj₂ q) = inj₂ q
    pf : mPF lhs ≡ mPF rhs
    pf i t (inj₁ q) = inj₁ q
    pf i t (inj₂ q) = inj₂ q
    rf : PathP (λ i → (t : 2Cont.S (M ⋉ K)) (q : 2Mon.PF (2Cont.M (M ⋉ K) t))
                        → 2Cont.M (M ⋉ K) t ⋉ 2Mon.RF (2Cont.M (M ⋉ K) t) (pf i t q) →²ᶜ 2Mon.RF (2Cont.M (M ⋉ K) t) q)
               (mRF lhs) (mRF rhs)
    rf i t (inj₁ q) = ren (idʳ {2Mon.RF (2Cont.M (M ⋉ K) t) (inj₁ q)} ∘ʳ π₂ʳ)
    rf i t (inj₂ q) = ren (idʳ {2Mon.RF (2Cont.M (M ⋉ K) t) (inj₂ q)} ∘ʳ π₂ʳ)

  sub-id : {S : Type} {M : S → 2Mon} (s : S) (pF : 2Mon.PF (M s))
          → sub (id²ᶜ {S ◃ M} ∣²ᶜ s) (ren (idʳ {2Mon.RF (M s) pF} ∘ʳ π₂ʳ)) ≡ id²ᶜ
  sub-id {S} {M} s pF =
      cong (λ z → ⟨ z , ren (idʳ ∘ʳ π₂ʳ) ⟩)
        (ren-◂ (idʳ {G} ∣ʳ s) π₁ʳ ∙ cong ren (lunitʳ {J = ⌜ M s ⌝} π₁ʳ))
    ∙ cong (λ z → ⟨ ren π₁ʳ , ren z ⟩) (lunitʳ π₂ʳ)
    ∙ ren-⟨⟩ {M s} {2Mon.RF (M s) pF}
    where G = S ◃ M

  ⟨⟩-∘ : {J : 2Cont} {M : 2Mon} {L H : 2Cont} (x : J →²ᶜ ⌜ M ⌝) (y : J →²ᶜ L) (c : H →²ᶜ J)
       → ⟨ x , y ⟩ ∘²ᶜ c ≡ ⟨ x ∘²ᶜ c , y ∘²ᶜ c ⟩
  ⟨⟩-∘ {J} {M} {L} {H} x@(xS ◃ xPX + xPF + xRF) y@(yS ◃ yPX + yPF + yRF) c@(cS ◃ cPX + cPF + cRF) i
    = (λ s → yS (cS s)) ◃ px i + pf i + rf i
    where
    lhs = ⟨ x , y ⟩ ∘²ᶜ c
    rhs = ⟨ x ∘²ᶜ c , y ∘²ᶜ c ⟩
    px : mPX lhs ≡ mPX rhs
    px i s (inj₁ q) = cPX s (xPX (cS s) q)
    px i s (inj₂ q) = cPX s (yPX (cS s) q)
    pf : mPF lhs ≡ mPF rhs
    pf i s (inj₁ q) = cPF s (xPF (cS s) q)
    pf i s (inj₂ q) = cPF s (yPF (cS s) q)
    rf : PathP (λ i → (s : 2Cont.S H) (q : _) → 2Cont.M H s ⋉ 2Mon.RF (2Cont.M H s) (pf i s q) →²ᶜ 2Mon.RF (2Cont.M (M ⋉ L) (yS (cS s))) q)
               (mRF lhs) (mRF rhs)
    rf i s (inj₁ q) = xRF (cS s) q ∘²ᶜ sub (c ∣²ᶜ s) (cRF s (xPF (cS s) q))
    rf i s (inj₂ q) = yRF (cS s) q ∘²ᶜ sub (c ∣²ᶜ s) (cRF s (yPF (cS s) q))

  sub-∘ : (x : ⌜ N ⌝ →²ᶜ ⌜ N' ⌝) (y : N ⋉ L →²ᶜ K') (c : ⌜ M ⌝ →²ᶜ ⌜ N ⌝) (d : M ⋉ K →²ᶜ L)
        → sub x y ∘²ᶜ sub c d ≡ sub (x ∘²ᶜ c) (y ∘²ᶜ sub c d)
  sub-∘ x y c d =
      ⟨⟩-∘ (x ◂ π₁ʳ) y (sub c d)
    ∙ cong (λ z → ⟨ z , y ∘²ᶜ sub c d ⟩)
        ( ◂-∘ x π₁ʳ (sub c d)
        ∙ cong (x ∘²ᶜ_) (π₁-β (c ◂ π₁ʳ) d)
        ∙ sym (∘-◂ x c π₁ʳ))

lunit²ᶜ : {H J : 2Cont} (α : H →²ᶜ J) → id²ᶜ ∘²ᶜ α ≡ α
lunit²ᶜ α = ren-∘ idʳ α ∙ ▸-id α

runit²ᶜ : {H J : 2Cont} (α : H →²ᶜ J) → α ∘²ᶜ id²ᶜ ≡ α
runit²ᶜ {S ◃ M} (αS ◃ αPX + αPF + αRF) i =
  αS ◃ αPX + αPF + λ s qF →
    (cong (αRF s qF ∘²ᶜ_) (sub-id {S} {M} s (αPF s qF)) ∙ runit²ᶜ (αRF s qF)) i

assoc²ᶜ : {H J K L : 2Cont} (γ : K →²ᶜ L) (β : J →²ᶜ K) (α : H →²ᶜ J)
        → (γ ∘²ᶜ β) ∘²ᶜ α ≡ γ ∘²ᶜ (β ∘²ᶜ α)
assoc²ᶜ (γS ◃ γPX + γPF + γRF) β@(βS ◃ βPX + βPF + βRF) α@(αS ◃ αPX + αPF + αRF) i
  = (γS ∘ βS ∘ αS)
  ◃ (λ s → αPX s ∘ βPX (αS s) ∘ γPX (βS (αS s)))
  + (λ s → αPF s ∘ βPF (αS s) ∘ γPF (βS (αS s)))
  + λ s wF → let γ' = γRF (βS (αS s)) wF ; vF = γPF (βS (αS s)) wF in
    ( assoc²ᶜ γ' (sub (β ∣²ᶜ αS s) (βRF (αS s) vF)) (sub (α ∣²ᶜ s) (αRF s (βPF (αS s) vF)))
    ∙ cong (γ' ∘²ᶜ_) (sub-∘ (β ∣²ᶜ αS s) (βRF (αS s) vF) (α ∣²ᶜ s) (αRF s (βPF (αS s) vF)))) i
