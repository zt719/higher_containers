{-# OPTIONS --cubical #-}

-- The key lemma (Lemma 9 of the note):
--
--   ∫_F Γ F → F (K F)  ≅  Σ (p : Γ.P). (s : R_p.S) → ∫_F (Γ ⊗ R_p.M s) F → K F
--
-- The end over the families A and the end over F are combined into one
-- end over the product category  𝒞 = (I → Set) × (Set → Set),  where
-- 𝕀 = Σ (p : Γ.P). R_p.S.  An integrand has the form
--
--   Δ_{A⁺} F⁻ × E F⁻ → Cod (A⁻ , F⁻) (A⁺ , F⁺)
--
-- with  G_A X = Σ p. (Σ s. A (p , s)) → X   and
--       Δ_A F = (i : 𝕀) → A i → N_i F,   N_(p,s) = R_p.M s.
--
-- Note that Δ_A F is the hom-set from A to the family N F, which is
-- what makes Coyoneda work.

module KeyLemma where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Bool using (Bool ; true ; false ; isSetBool)
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Sum as ⊎ using (_⊎_ ; inl ; inr)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Constructions.BinProduct using (_×C_)

open import Ends
open import Categories
open import Cont2
open import Shift using (_×F_)
open import Sums using (ΣP ; substΣ≡)
open import Facts using (ΠP ; endΠ)
open import Param using (NatIso ; endCong)
open import Fresh using (Laws ; Lδ ; fresh)
open import Shift using (CoprodWith ; module CoprodWith)
open import Theorem2 using (KeyLemma ; representation)

open Category hiding (_∘_)
open Functor
open Iso
open Prof
open NatIso

------------------------------------------------------------------------
-- Maps between functors

idF : {F : Fun} → FUN [ F , F ]
idF = FUN .id

inrF : {G F : Fun} → FUN [ F , G ⊎F F ]
inrF = wedge (λ X → inr) (λ f → refl)

_⊎M_ : {G G' F F' : Fun} → FUN [ G , G' ] → FUN [ F , F' ] → FUN [ G ⊎F F , G' ⊎F F' ]
α ⊎M β = wedge (λ X → ⊎.map (at α X) (at β X))
  (λ f → funExt λ
    { (inl g) → cong inl (funExt⁻ (nat α f) g)
    ; (inr x) → cong inr (funExt⁻ (nat β f) x) })

caseF : {G F Z : Fun} → FUN [ G , Z ] → FUN [ F , Z ] → FUN [ G ⊎F F , Z ]
caseF α β = wedge (λ X → ⊎.rec (at α X) (at β X))
  (λ f → funExt λ
    { (inl g) → funExt⁻ (nat α f) g
    ; (inr x) → funExt⁻ (nat β f) x })

-- maps between functors are equal if their components are
FUN≡ : {F F' : Fun} {α β : FUN [ F , F' ]} → (∀ X x → at α X x ≡ at β X x) → α ≡ β
FUN≡ p = End≡ λ X → funExt (p X)

-- two steps of a functor on FUN are one step along the composite
seq₂ : (H : Functor FUN (SET ℓ-zero)) {X Y Z : Fun} (f : FUN [ X , Y ]) (g : FUN [ Y , Z ])
       (x : ⟨ H .F-ob X ⟩) → H .F-hom g (H .F-hom f x) ≡ H .F-hom (f ⋆⟨ FUN ⟩ g) x
seq₂ H f g x = sym (funExt⁻ (H .F-seq f g) x)

-- a functor on FUN respects equal composites
seqEq : (H : Functor FUN (SET ℓ-zero)) {X Y Y' Z : Fun}
        (f : FUN [ X , Y ]) (g : FUN [ Y , Z ]) (f' : FUN [ X , Y' ]) (g' : FUN [ Y' , Z ])
      → (∀ W w → at g W (at f W w) ≡ at g' W (at f' W w))
      → (x : ⟨ H .F-ob X ⟩) → H .F-hom g (H .F-hom f x) ≡ H .F-hom g' (H .F-hom f' x)
seqEq H f g f' g' e x =
  seq₂ H f g x ∙ cong (λ k → H .F-hom k x) (FUN≡ e) ∙ sym (seq₂ H f' g' x)

------------------------------------------------------------------------
-- The setting

module Setup (P₀ : hSet ℓ-zero) (R : ⟨ P₀ ⟩ → Cont₂) where

  Γ : Mon
  Γ = mon P₀ R

  S' : ⟨ P₀ ⟩ → hSet ℓ-zero
  S' p = Cont₂.S (R p)

  𝕀 : hSet ℓ-zero
  𝕀 = (Σ ⟨ P₀ ⟩ λ p → ⟨ S' p ⟩) , isSetΣ (str P₀) (λ p → str (S' p))

  N : ⟨ 𝕀 ⟩ → Functor FUN (SET ℓ-zero)
  N (p , s) = ⟦ Cont₂.M (R p) s ⟧m

  𝒜 : Category (ℓ-suc ℓ-zero) ℓ-zero
  𝒜 = FAM 𝕀

  𝒞 : Category (ℓ-suc ℓ-zero) (ℓ-suc ℓ-zero)
  𝒞 = 𝒜 ×C FUN

  -- the family N F
  NF : Fun → ob 𝒜
  NF F i = N i .F-ob F

  ----------------------------------------------------------------------
  -- G_A X = Σ p. (Σ s. A (p , s)) → X

  ΣA : ob 𝒜 → ⟨ P₀ ⟩ → hSet ℓ-zero
  ΣA A p = (Σ ⟨ S' p ⟩ λ s → ⟨ A (p , s) ⟩) , isSetΣ (str (S' p)) (λ s → str (A (p , s)))

  G : ob 𝒜 → Fun
  G A = ΣF P₀ λ p → SET ℓ-zero [ ΣA A p ,-]

  -- G is contravariant in A
  Gmap : {A A' : ob 𝒜} → 𝒜 [ A' , A ] → FUN [ G A , G A' ]
  Gmap f = wedge (λ X (p , h) → p , λ (s , a) → h (s , f (p , s) a)) (λ g → refl)

  ----------------------------------------------------------------------
  -- Δ_A F = 𝒜 (A , N F)

  Δ : ob 𝒜 → Fun → Type
  Δ A F = 𝒜 [ A , NF F ]

  ΔA : {A A' : ob 𝒜} {F : Fun} → 𝒜 [ A , A' ] → Δ A' F → Δ A F
  ΔA f d i a = d i (f i a)

  ΔF : {A : ob 𝒜} {F F' : Fun} → FUN [ F , F' ] → Δ A F → Δ A F'
  ΔF g d i a = N i .F-hom g (d i a)

  ----------------------------------------------------------------------
  -- Profunctors on 𝒞

  -- Δ_{A⁺} F⁻ × E F⁻ → Cod x y
  DomCod : (E : Functor FUN (SET ℓ-zero)) → Prof 𝒞 ℓ-zero → Prof 𝒞 ℓ-zero
  P (DomCod E Cod) (A⁻ , F⁻) (A⁺ , F⁺) = Δ A⁺ F⁻ × ⟨ E .F-ob F⁻ ⟩ → P Cod (A⁻ , F⁻) (A⁺ , F⁺)
  isSetP (DomCod E Cod) = isSetΠ λ _ → isSetP Cod
  lmap (DomCod E Cod) {y = (A⁺ , _)} (fA , fF) h (d , e) =
    lmap Cod (fA , fF) (h (ΔF {A = A⁺} fF d , E .F-hom fF e))
  rmap (DomCod E Cod) {x = (_ , F⁻)} {y = (A , _)} {y' = (A' , _)} (gA , gF) h (d , e) =
    rmap Cod (gA , gF) (h (ΔA {A = A} {A' = A'} {F = F⁻} gA d , e))

  -- L (G_{A⁻} + F⁺)
  CodL : Functor FUN (SET ℓ-zero) → Prof 𝒞 ℓ-zero
  P (CodL L) (A⁻ , F⁻) (A⁺ , F⁺) = ⟨ L .F-ob (G A⁻ ⊎F F⁺) ⟩
  isSetP (CodL L) = str (L .F-ob _)
  lmap (CodL L) {x = (A , _)} {x' = (A' , _)} {y = (_ , F⁺)} (fA , fF) =
    L .F-hom (_⊎M_ {F = F⁺} (Gmap {A = A} {A' = A'} fA) idF)
  rmap (CodL L) {x = (A , _)} (gA , gF) = L .F-hom (_⊎M_ {G = G A} idF gF)

  ----------------------------------------------------------------------
  -- Coyoneda and shift, in one step:
  --
  --   ∫_F Γ F × E F → L F  ≅  ∫_{A,F} Δ_A F × E F → L (G_A + F)

  module CoyShift (E L : Functor FUN (SET ℓ-zero)) where

    -- maps, with all objects explicit
    ιF : (A : ob 𝒜) (F : Fun) → FUN [ F , G A ⊎F F ]
    ιF A F = inrF {G A} {F}

    id⊎ : (A : ob 𝒜) {F F' : Fun} → FUN [ F , F' ] → FUN [ G A ⊎F F , G A ⊎F F' ]
    id⊎ A {F} {F'} g = _⊎M_ {G A} {G A} {F} {F'} (idF {G A}) g

    G⊎ : {A A' : ob 𝒜} → 𝒜 [ A , A' ] → (F : Fun) → FUN [ G A' ⊎F F , G A ⊎F F ]
    G⊎ {A} {A'} f F = _⊎M_ {G A'} {G A} {F} {F} (Gmap {A'} {A} f) (idF {F})

    -- the generic element of Γ (G_A + F), built from d : Δ_A F
    γ : (A : ob 𝒜) (F : Fun) → Δ A F → ⟨ ⟦ Γ ⟧m .F-ob (G A ⊎F F) ⟩
    γ A F d p = inl (p , λ (s , a) → s , N (p , s) .F-hom (ιF A F) (d (p , s) a))

    -- both sides of the wedge condition use  F → G_A + F'
    -- (H = N i or H = E)
    shift-eq : (H : Functor FUN (SET ℓ-zero)) {A A' : ob 𝒜} {F F' : Fun}
               (fA : 𝒜 [ A , A' ]) (fF : FUN [ F , F' ]) (y : ⟨ H .F-ob F ⟩)
             → H .F-hom (id⊎ A fF) (H .F-hom (ιF A F) y)
             ≡ H .F-hom (G⊎ {A} {A'} fA F') (H .F-hom (ιF A' F') (H .F-hom fF y))
    shift-eq H {A} {A'} {F} {F'} fA fF y =
        seqEq H (ιF A F) (id⊎ A fF) (fF ⋆⟨ FUN ⟩ ιF A' F') (G⊎ {A} {A'} fA F') (λ W w → refl) y
      ∙ cong (H .F-hom (G⊎ {A} {A'} fA F')) (sym (seq₂ H fF (ιF A' F') y))

    module _ (α : Nat (⟦ Γ ⟧m ×F E) L) where

      fwd-at : (A : ob 𝒜) (F : Fun) → Δ A F × ⟨ E .F-ob F ⟩ → ⟨ L .F-ob (G A ⊎F F) ⟩
      fwd-at A F (d , e) = at α (G A ⊎F F) (γ A F d , E .F-hom (ιF A F) e)

      fwd-nat : {A A' : ob 𝒜} {F F' : Fun} (fA : 𝒜 [ A , A' ]) (fF : FUN [ F , F' ])
                (d' : Δ A' F) (e : ⟨ E .F-ob F ⟩)
              → L .F-hom (id⊎ A fF) (fwd-at A F (ΔA {A} {A'} {F} fA d' , e))
              ≡ L .F-hom (G⊎ {A} {A'} fA F') (fwd-at A' F' (ΔF {A'} {F} {F'} fF d' , E .F-hom fF e))
      fwd-nat {A} {A'} {F} {F'} fA fF d' e =
          funExt⁻ (nat α (id⊎ A fF)) _
        ∙ cong (at α (G A ⊎F F'))
            (ΣPathP ( funExt (λ p → cong inl (ΣPathP (refl , funExt λ (s , a) →
                        ΣPathP (refl , shift-eq (N (p , s)) {A} {A'} {F} {F'} fA fF (d' (p , s) (fA (p , s) a))))))
                    , shift-eq E {A} {A'} {F} {F'} fA fF e))
        ∙ sym (funExt⁻ (nat α (G⊎ {A} {A'} fA F')) _)

    fwd : Nat (⟦ Γ ⟧m ×F E) L → End (DomCod E (CodL L))
    fwd α = wedge (λ (A , F) → fwd-at α A F)
                  (λ {(A , F)} {(A' , F')} (fA , fF) → funExt λ (d' , e) →
                     fwd-nat α {A} {A'} {F} {F'} fA fF d' e)

    ------------------------------------------------------------------
    -- Backwards: evaluate at the family A = N F with the identity,
    -- and send the generic G_A back along  case u id : G_A + F → F,
    -- where u : G_{N F} → F comes from the element of Γ F.

    idA : (A : ob 𝒜) → 𝒜 [ A , A ]
    idA A = 𝒜 .id {A}

    Ng : {F F' : Fun} → FUN [ F , F' ] → 𝒜 [ NF F , NF F' ]
    Ng g i = N i .F-hom g

    u : (F : Fun) → ⟨ ⟦ Γ ⟧m .F-ob F ⟩ → FUN [ G (NF F) , F ]
    u F γ₀ = wedge (λ X (p , h) → F .F-hom {ΣA (NF F) p} {X} h (γ₀ p))
                   (λ {X} {Y} g → funExt λ (p , h) →
                      sym (funExt⁻ (F .F-seq {ΣA (NF F) p} {X} {Y} h g) (γ₀ p)))

    cu : (F : Fun) → ⟨ ⟦ Γ ⟧m .F-ob F ⟩ → FUN [ G (NF F) ⊎F F , F ]
    cu F γ₀ = caseF {G (NF F)} {F} {F} (u F γ₀) (idF {F})

    module _ (β : End (DomCod E (CodL L))) where

      bwd-at : (F : Fun) → ⟨ (⟦ Γ ⟧m ×F E) .F-ob F ⟩ → ⟨ L .F-ob F ⟩
      bwd-at F (γ₀ , e) = L .F-hom (cu F γ₀) (at β (NF F , F) (idA (NF F) , e))

      module W {F F' : Fun} (g : FUN [ F , F' ]) (e : ⟨ E .F-ob F ⟩) where

        b₁ = at β (NF F , F) (idA (NF F) , e)
        b₂ = at β (NF F , F') (Ng g , E .F-hom g e)
        b₃ = at β (NF F' , F') (idA (NF F') , E .F-hom g e)

        -- the wedge condition along (id , g) : (N F , F) → (N F , F')
        W₁ : L .F-hom (id⊎ (NF F) g) b₁ ≡ L .F-hom (G⊎ {NF F} {NF F} (idA (NF F)) F') b₂
        W₁ = funExt⁻ (nat β {NF F , F} {NF F , F'} (idA (NF F) , g)) (idA (NF F) , e)

        -- the wedge condition along (N g , id) : (N F , F') → (N F' , F')
        W₂ : L .F-hom (id⊎ (NF F) (idF {F'})) b₂
           ≡ L .F-hom (G⊎ {NF F} {NF F'} (Ng g) F')
               (at β (NF F' , F') (ΔF {NF F'} {F'} {F'} (idF {F'}) (idA (NF F')) ,
                                    E .F-hom (idF {F'}) (E .F-hom g e)))
        W₂ = funExt⁻ (nat β {NF F , F'} {NF F' , F'} (Ng g , idF {F'}))
                     (idA (NF F') , E .F-hom g e)

        b₃' : at β (NF F' , F') (ΔF {NF F'} {F'} {F'} (idF {F'}) (idA (NF F')) ,
                                  E .F-hom (idF {F'}) (E .F-hom g e)) ≡ b₃
        b₃' = cong (at β (NF F' , F'))
                (ΣPathP ( funExt (λ i → funExt λ a → funExt⁻ (N i .F-id) a)
                        , funExt⁻ (E .F-id) (E .F-hom g e)))

        id⊎id : L .F-hom (id⊎ (NF F) (idF {F'})) b₂ ≡ b₂
        id⊎id = cong (λ k → L .F-hom k b₂)
                  (FUN≡ {α = id⊎ (NF F) (idF {F'})} {β = idF}
                        λ X → λ { (inl x) → refl ; (inr y) → refl })
              ∙ funExt⁻ (L .F-id) b₂

      module _ {F F' : Fun} (g : FUN [ F , F' ]) (γ₀ : ⟨ ⟦ Γ ⟧m .F-ob F ⟩) (e : ⟨ E .F-ob F ⟩) where
        open W g e

        bwd-nat : L .F-hom g (bwd-at F (γ₀ , e))
                ≡ bwd-at F' (⟦ Γ ⟧m .F-hom g γ₀ , E .F-hom g e)
        bwd-nat =
            seq₂ L (cu F γ₀) g b₁
          ∙ cong (λ k → L .F-hom k b₁)
              (FUN≡ {α = cu F γ₀ ⋆⟨ FUN ⟩ g}
                    {β = id⊎ (NF F) g ⋆⟨ FUN ⟩ caseF {G (NF F)} {F'} {F'} (u F γ₀ ⋆⟨ FUN ⟩ g) idF}
                    λ X → λ { (inl x) → refl ; (inr y) → refl })
          ∙ sym (seq₂ L (id⊎ (NF F) g) (caseF (u F γ₀ ⋆⟨ FUN ⟩ g) idF) b₁)
          ∙ cong (L .F-hom (caseF (u F γ₀ ⋆⟨ FUN ⟩ g) idF))
              ( W₁
              ∙ cong (L .F-hom (G⊎ {NF F} {NF F} (idA (NF F)) F')) (sym id⊎id ∙ W₂)
              ∙ cong (λ b → L .F-hom (G⊎ {NF F} {NF F} (idA (NF F)) F')
                              (L .F-hom (G⊎ {NF F} {NF F'} (Ng g) F') b)) b₃')
          ∙ cong (L .F-hom (caseF (u F γ₀ ⋆⟨ FUN ⟩ g) idF))
              (seq₂ L (G⊎ {NF F} {NF F'} (Ng g) F') (G⊎ {NF F} {NF F} (idA (NF F)) F') b₃)
          ∙ seq₂ L (G⊎ {NF F} {NF F'} (Ng g) F' ⋆⟨ FUN ⟩ G⊎ {NF F} {NF F} (idA (NF F)) F')
                   (caseF (u F γ₀ ⋆⟨ FUN ⟩ g) idF) b₃
          ∙ cong (λ k → L .F-hom k b₃)
              (FUN≡ {α = (G⊎ {NF F} {NF F'} (Ng g) F' ⋆⟨ FUN ⟩ G⊎ {NF F} {NF F} (idA (NF F)) F')
                          ⋆⟨ FUN ⟩ caseF (u F γ₀ ⋆⟨ FUN ⟩ g) idF}
                    {β = cu F' (⟦ Γ ⟧m .F-hom g γ₀)}
                    λ X → λ { (inl (p , h)) →
                                cong (at g X) (funExt⁻ (F .F-seq {ΣA (NF F) p} {ΣA (NF F') p} {X}
                                                         (λ (s , a) → s , N (p , s) .F-hom g a) h) (γ₀ p))
                              ∙ sym (funExt⁻ (nat g {ΣA (NF F') p} {X} h)
                                       (F .F-hom {ΣA (NF F) p} {ΣA (NF F') p}
                                          (λ (s , a) → s , N (p , s) .F-hom g a) (γ₀ p)))
                            ; (inr y) → refl })

    bwd : End (DomCod E (CodL L)) → Nat (⟦ Γ ⟧m ×F E) L
    bwd β = wedge (bwd-at β) (λ g → funExt λ (γ₀ , e) → bwd-nat β g γ₀ e)

    ------------------------------------------------------------------
    -- bwd ∘ fwd = id: naturality of α along case u id, and
    -- case u id ∘ inr = id

    bwd-fwd : (α : Nat (⟦ Γ ⟧m ×F E) L) → bwd (fwd α) ≡ α
    bwd-fwd α = End≡ λ F → funExt λ (γ₀ , e) →
        funExt⁻ (nat α (cu F γ₀)) _
      ∙ cong (at α F)
          (ΣPathP ( funExt (λ p →
                      cong (λ h → F .F-hom {ΣA (NF F) p} {ΣA (NF F) p} h (γ₀ p))
                           (funExt λ (s , a) → ΣPathP (refl , back (N (p , s)) a))
                    ∙ funExt⁻ (F .F-id) (γ₀ p))
                  , back E e))
      where
      -- H (case u id) (H inr x) = x
      back : {F : Fun} {γ₀ : ⟨ ⟦ Γ ⟧m .F-ob F ⟩} (H : Functor FUN (SET ℓ-zero)) (x : ⟨ H .F-ob F ⟩)
           → H .F-hom (cu F γ₀) (H .F-hom (ιF (NF F) F) x) ≡ x
      back {F} {γ₀} H x =
          seq₂ H (ιF (NF F) F) (cu F γ₀) x
        ∙ cong (λ k → H .F-hom k x) (FUN≡ {α = ιF (NF F) F ⋆⟨ FUN ⟩ cu F γ₀} {β = idF} λ X y → refl)
        ∙ funExt⁻ (H .F-id) x

    ------------------------------------------------------------------
    -- fwd ∘ bwd = id: two wedge conditions of β, along  (id , inr)
    -- and (d , id), and the identity  case u id = Q ⋆ k  at F'' = G_A + F.

    fwd-bwd : (β : End (DomCod E (CodL L))) → fwd (bwd β) ≡ β
    fwd-bwd β = End≡ λ (A , F) → funExt λ (d , e) → main A F d e
      where
      module _ (A : ob 𝒜) (F : Fun) (d : Δ A F) (e : ⟨ E .F-ob F ⟩) where
        F'' = G A ⊎F F
        γ' = γ A F d
        open W β (ιF A F) e

        k : FUN [ G (NF F) ⊎F F'' , F'' ]
        k = caseF {G (NF F)} {F''} {F''} (Gmap {NF F} {A} d ⋆⟨ FUN ⟩ inlF) idF
          where
          inlF : FUN [ G A , F'' ]
          inlF = wedge (λ X → inl) (λ f → refl)

        Q : FUN [ G (NF F'') ⊎F F'' , G (NF F) ⊎F F'' ]
        Q = G⊎ {NF F} {NF F''} (Ng (ιF A F)) F'' ⋆⟨ FUN ⟩ G⊎ {NF F} {NF F} (idA (NF F)) F''

        -- step a: the wedge condition along (d , id) : (A , F) → (N F , F)
        Wa : L .F-hom (id⊎ A (idF {F})) (at β (A , F) (d , e))
           ≡ L .F-hom (G⊎ {A} {NF F} d F)
               (at β (NF F , F) (ΔF {NF F} {F} {F} (idF {F}) (idA (NF F)) , E .F-hom (idF {F}) e))
        Wa = funExt⁻ (nat β {A , F} {NF F , F} (d , idF {F})) (idA (NF F) , e)

        Wa' : at β (A , F) (d , e) ≡ L .F-hom (G⊎ {A} {NF F} d F) b₁
        Wa' = sym ( cong (λ k' → L .F-hom k' (at β (A , F) (d , e)))
                      (FUN≡ {α = id⊎ A (idF {F})} {β = idF} λ X → λ { (inl x) → refl ; (inr y) → refl })
                  ∙ funExt⁻ (L .F-id) (at β (A , F) (d , e)))
            ∙ Wa
            ∙ cong (λ b → L .F-hom (G⊎ {A} {NF F} d F) (at β (NF F , F) b))
                (ΣPathP ( funExt (λ i → funExt λ a → funExt⁻ (N i .F-id) a)
                        , funExt⁻ (E .F-id) e))

        main : fwd-at (bwd β) A F (d , e) ≡ at β (A , F) (d , e)
        main =
            cong (λ k' → L .F-hom k' b₃)
              (FUN≡ {α = cu F'' γ'} {β = Q ⋆⟨ FUN ⟩ k}
                    λ X → λ { (inl (p , h)) → refl ; (inr y) → refl })
          ∙ sym (seq₂ L Q k b₃)
          ∙ cong (L .F-hom k)
              ( sym (seq₂ L (G⊎ {NF F} {NF F''} (Ng (ιF A F)) F'') (G⊎ {NF F} {NF F} (idA (NF F)) F'') b₃)
              ∙ cong (L .F-hom (G⊎ {NF F} {NF F} (idA (NF F)) F''))
                  ( cong (L .F-hom (G⊎ {NF F} {NF F''} (Ng (ιF A F)) F'')) (sym b₃')
                  ∙ sym W₂ ∙ id⊎id)
              ∙ sym W₁)
          ∙ seq₂ L (id⊎ (NF F) (ιF A F)) k b₁
          ∙ cong (λ k' → L .F-hom k' b₁)
              (FUN≡ {α = id⊎ (NF F) (ιF A F) ⋆⟨ FUN ⟩ k} {β = G⊎ {A} {NF F} d F}
                    λ X → λ { (inl x) → refl ; (inr y) → refl })
          ∙ sym Wa'

    coyShift : Iso (Nat (⟦ Γ ⟧m ×F E) L) (End (DomCod E (CodL L)))
    fun coyShift = fwd
    inv coyShift = bwd
    rightInv coyShift = fwd-bwd
    leftInv coyShift = bwd-fwd

  ----------------------------------------------------------------------
  -- Splitting (Lemma 10 of the note): with E = 1, a wedge into a sum
  -- lands in one summand.  The tag at (A , F) is the tag at (0 , F),
  -- along ! : 0 → A, and that is the tag at (0 , 1), along F → 1;
  -- Δ_0 F is contractible.

  UnitF : Functor FUN (SET ℓ-zero)
  F-ob UnitF _ = Unit , isSetUnit
  F-hom UnitF _ x = x
  F-id UnitF = refl
  F-seq UnitF _ _ = refl

  O : ob 𝒜
  O = fst (FAM-initial 𝕀)

  !A : (A : ob 𝒜) → 𝒜 [ O , A ]
  !A A = fst (snd (FAM-initial 𝕀) A)

  𝟙F : Fun
  𝟙F = fst FUN-terminal

  !F : (F : Fun) → FUN [ F , 𝟙F ]
  !F F = fst (snd FUN-terminal F)

  isPropΔO : (F : Fun) → isProp (Δ O F)
  isPropΔO F d d' = funExt λ i → funExt λ ()

  module Split (T : hSet ℓ-zero) (L : ⟨ T ⟩ → Prof 𝒞 ℓ-zero) where

    private
      Q = DomCod UnitF (ΣP T L)

      Rf : (x y : ob 𝒞) → ⟨ T ⟩ → Type
      Rf x y t = P (L t) x y

    module _ (α : End Q) where

      tag : (A : ob 𝒜) (F : Fun) → Δ A F → ⟨ T ⟩
      tag A F d = fst (at α (A , F) (d , tt))

      t₀ : ⟨ T ⟩
      t₀ = tag O 𝟙F (!A (NF 𝟙F))

      τ : (A : ob 𝒜) (F : Fun) (d : Δ A F) → tag A F d ≡ t₀
      τ A F d =
          cong (tag A F) (funExt λ i → funExt λ a → sym (funExt⁻ (N i .F-id) (d i a)))
        ∙ sym (cong fst (funExt⁻ (nat α {O , F} {A , F} (!A A , idF {F})) (d , tt)))
        ∙ cong fst (funExt⁻ (nat α {O , F} {O , 𝟙F} (idA' , !F F)) (ΔA {O} {A} {F} (!A A) d , tt))
        ∙ cong (tag O 𝟙F) (isPropΔO 𝟙F _ _)
        where
        idA' = 𝒜 .id {O}

      cmp : (A : ob 𝒜) (F : Fun) → Δ A F × Unit → Rf (A , F) (A , F) t₀
      cmp A F (d , _) = subst (Rf (A , F) (A , F)) (τ A F d) (snd (at α (A , F) (d , tt)))

      cmp-nat : {x y : ob 𝒞} (f : 𝒞 [ x , y ]) (d' : Δ (fst y) (snd x))
              → rmap (L t₀) f (cmp (fst x) (snd x) (ΔA {fst x} {fst y} {snd x} (fst f) d' , tt))
              ≡ lmap (L t₀) f (cmp (fst y) (snd y) (ΔF {fst y} {snd x} {snd y} (snd f) d' , tt))
      cmp-nat {x} {y} f d' =
          sym (substCommSlice (Rf x x) (Rf x y) (λ t → rmap (L t) f) (τ _ _ _) _)
        ∙ substΣ≡ (str T) (Rf x y) (funExt⁻ (nat α f) (d' , tt)) (τ _ _ _) (τ _ _ _)
        ∙ substCommSlice (Rf y y) (Rf x y) (λ t → lmap (L t) f) (τ _ _ _) _

    split : Iso (End Q) (Σ ⟨ T ⟩ λ t → End (DomCod UnitF (L t)))
    fun split α = t₀ α , wedge (λ (A , F) → cmp α A F)
                               (λ {x} {y} f → funExt λ (d' , _) → cmp-nat α {x} {y} f d')
    inv split (t , β) = wedge (λ x de → t , at β x de)
                              (λ f → funExt λ de → cong (t ,_) (funExt⁻ (nat β f) de))
    rightInv split (t , β) = ΣPathP
      ( refl
      , End≡ λ (A , F) → funExt λ (d , _) →
          cong (λ q → subst (Rf (A , F) (A , F)) q (at β (A , F) (d , tt))) (str T _ _ _ refl)
        ∙ transportRefl (at β (A , F) (d , tt)))
    leftInv split α = End≡ λ (A , F) → funExt λ (d , _) →
      ΣPathP ( sym (τ α A F d)
             , symP (subst-filler (Rf (A , F) (A , F)) (τ α A F d) (snd (at α (A , F) (d , tt)))))

  ----------------------------------------------------------------------
  -- A natural iso of codomains lifts to DomCod

  domCodCong : (E : Functor FUN (SET ℓ-zero)) {Cod Cod' : Prof 𝒞 ℓ-zero}
             → NatIso Cod Cod' → NatIso (DomCod E Cod) (DomCod E Cod')
  isoAt (domCodCong E φ) a b = codomainIso (isoAt φ a b)
  fun-l (domCodCong E φ) f h = funExt λ de → fun-l φ f _
  fun-r (domCodCong E φ) f h = funExt λ de → fun-r φ f _

  ----------------------------------------------------------------------
  -- The middle steps, for a fixed target K

  module Middle (K : Functor FUN (SET ℓ-zero)) where

    -- (Σ s. A⁻ (p , s)) → K (G_{A⁻} + F⁺)
    Cod3 : ⟨ P₀ ⟩ → Prof 𝒞 ℓ-zero
    P (Cod3 p) (A⁻ , F⁻) (A⁺ , F⁺) = ⟨ ΣA A⁻ p ⟩ → ⟨ K .F-ob (G A⁻ ⊎F F⁺) ⟩
    isSetP (Cod3 p) = isSetΠ λ _ → str (K .F-ob _)
    lmap (Cod3 p) {x = (A , _)} {x' = (A' , _)} {y = (_ , F⁺)} (fA , fF) h (s , a) =
      K .F-hom (_⊎M_ {F = F⁺} (Gmap {A = A} {A' = A'} fA) idF) (h (s , fA (p , s) a))
    rmap (Cod3 p) {x = (A , _)} (gA , gF) h σ = K .F-hom (_⊎M_ {G = G A} idF gF) (h σ)

    -- F⁺ (K (G_{A⁻} + F⁺))
    CodF : Prof 𝒞 ℓ-zero
    P CodF (A⁻ , F⁻) (A⁺ , F⁺) = ⟨ F⁺ .F-ob (K .F-ob (G A⁻ ⊎F F⁺)) ⟩
    isSetP CodF {y = (_ , F⁺)} = str (F⁺ .F-ob _)
    lmap CodF {x = (A , _)} {x' = (A' , _)} {y = (_ , F⁺)} (fA , fF) =
      F⁺ .F-hom (K .F-hom (_⊎M_ {F = F⁺} (Gmap {A = A} {A' = A'} fA) idF))
    rmap CodF {x = (A , _)} {y = (_ , F⁺)} {y' = (_ , F⁺⁺)} (gA , gF) y =
      at gF _ (F⁺ .F-hom (K .F-hom (_⊎M_ {G = G A} idF gF)) y)

    Two : Bool → Prof 𝒞 ℓ-zero
    Two true = ΣP P₀ Cod3
    Two false = CodF

    -- K at (G_{A⁻} + F⁺) splits into the two summands
    toTwo : NatIso (CodL (appF K)) (ΣP (Bool , isSetBool) Two)
    fun (isoAt toTwo a b) (inl g) = true , g
    fun (isoAt toTwo a b) (inr y) = false , y
    inv (isoAt toTwo a b) (true , g) = inl g
    inv (isoAt toTwo a b) (false , y) = inr y
    rightInv (isoAt toTwo a b) (true , g) = refl
    rightInv (isoAt toTwo a b) (false , y) = refl
    leftInv (isoAt toTwo a b) (inl g) = refl
    leftInv (isoAt toTwo a b) (inr y) = refl
    fun-l toTwo f (inl g) = refl
    fun-l toTwo f (inr y) = refl
    fun-r toTwo f (inl g) = refl
    fun-r toTwo f (inr y) = refl

    -- the summand F (K (G_A + F)) has no wedges: at A = 0, F = 0 it is empty
    𝟘F : Fun
    𝟘F = fst FUN-initial

    vanish : End (DomCod UnitF CodF) → ⊥
    vanish α = at α (O , 𝟘F) (!A (NF 𝟘F) , tt)

    dropFalse : {B : Bool → Type (ℓ-suc ℓ-zero)} → (B false → ⊥) → Iso (Σ Bool B) (B true)
    fun (dropFalse h) (true , b) = b
    fun (dropFalse h) (false , b) = ⊥.rec (h b)
    inv (dropFalse h) b = true , b
    rightInv (dropFalse h) b = refl
    leftInv (dropFalse h) (true , b) = refl
    leftInv (dropFalse h) (false , b) = ⊥.rec (h b)

    ------------------------------------------------------------------
    -- Fresh element.  The object δ' = (δ_(p,s) , 0) of 𝒞 represents
    -- A (p , s):  𝒞 (δ' , (A , F)) ≅ A (p , s).

    module _ (p : ⟨ P₀ ⟩) where

      δ' : ⟨ S' p ⟩ → ob 𝒞
      δ' s = δ 𝕀 (p , s) , 𝟘F

      !0 : (F : Fun) → FUN [ 𝟘F , F ]
      !0 F = fst (snd FUN-initial F)

      !0-unique : {F : Fun} (f g : FUN [ 𝟘F , F ]) → f ≡ g
      !0-unique {F} f g = isContr→isProp (snd FUN-initial F) f g

      L₀ : Prof 𝒞 ℓ-zero
      L₀ = DomCod UnitF (CodL K)

      Fr : ⟨ S' p ⟩ → Prof 𝒞 (ℓ-suc ℓ-zero)
      Fr s = cov (𝒞 [ δ' s ,-]) ⇒P L₀

      -- (Δ → (Σ s. A (p , s)) → K)  ≅  (s : S'_p) → 𝒞 (δ' s , -) → Δ → K
      toFr : NatIso (DomCod UnitF (Cod3 p)) (ΠP ⟨ S' p ⟩ Fr)
      fun (isoAt toFr (A , F) b) h s (c₁ , c₂) de = h de (s , c₁ (p , s) refl)
      inv (isoAt toFr (A , F) b) k de (s , a) =
        k s (inv (δ-rep 𝕀 (p , s) A) a , !0 F) de
      rightInv (isoAt toFr (A , F) b) k = funExt λ s → funExt λ (c₁ , c₂) → funExt λ de →
        cong (λ c → k s c de) (≡-× (leftInv (δ-rep 𝕀 (p , s) A) c₁) (!0-unique _ c₂))
      leftInv (isoAt toFr (A , F) b) h = funExt λ de → funExt λ (s , a) →
        cong (λ a' → h de (s , a')) (rightInv (δ-rep 𝕀 (p , s) A) a)
      fun-l toFr f h = refl
      fun-r toFr f h = refl

      -- coproducts with δ' s
      δ+𝒞 : (s : ⟨ S' p ⟩) → CoprodWith 𝒞 (δ' s)
      δ+𝒞 s = record
        { plus = λ (A , F) → D.plus A , F
        ; inl = λ {(A , F)} → D.inl {A} , !0 F
        ; inr = λ {(A , F)} → D.inr {A} , idF {F}
        ; case = λ {(A , F)} {(Z , H)} (f₁ , f₂) (g₁ , g₂) → D.case {A} {Z} f₁ g₁ , g₂
        ; βl = λ {(A , F)} {(Z , H)} (f₁ , f₂) (g₁ , g₂) →
                 ≡-× (D.βl {A} {Z} f₁ g₁) (!0-unique _ _)
        ; βr = λ {(A , F)} {(Z , H)} (f₁ , f₂) (g₁ , g₂) →
                 ≡-× (D.βr {A} {Z} f₁ g₁) (FUN .⋆IdL g₂)
        ; uniq = λ {(A , F)} {(Z , H)} (h₁ , h₂) q r →
            ≡-× (D.uniq {A} {Z} h₁ (cong fst q) (cong fst r)) (sym (FUN .⋆IdL h₂) ∙ cong snd r) }
        where module D = CoprodWith (δ+ 𝕀 (p , s))

      -- a functor on FUN respects maps with equal components
      Kp : (H : Functor FUN (SET ℓ-zero)) {X Y : Fun} (k k' : FUN [ X , Y ])
         → (∀ W w → at k W w ≡ at k' W w) → (z : ⟨ H .F-ob X ⟩) → H .F-hom k z ≡ H .F-hom k' z
      Kp H k k' e z = cong (λ k'' → H .F-hom k'' z) (FUN≡ {α = k} {β = k'} e)

      ΔF-id : {A : ob 𝒜} {F : Fun} (d : Δ A F) → ΔF {A} {F} {F} (idF {F}) d ≡ d
      ΔF-id d = funExt λ i → funExt λ a → funExt⁻ (N i .F-id) (d i a)

      laws₀ : Laws L₀
      Laws.lmap-id laws₀ {x = (A , F)} {y = (B , H)} h = funExt λ (d , t) →
          cong (K .F-hom _) (cong (λ d' → h (d' , t)) (ΔF-id {B} {F} d))
        ∙ Kp K (_⊎M_ {F = H} (Gmap {A = A} {A' = A} (𝒜 .id {A})) idF) idF
               (λ W → λ { (inl x) → refl ; (inr y) → refl }) _
        ∙ funExt⁻ (K .F-id) _
      Laws.rmap-id laws₀ {x = (A , F)} {y = (B , H)} h = funExt λ (d , t) →
          Kp K (_⊎M_ {G = G A} idF (idF {H})) idF
               (λ W → λ { (inl x) → refl ; (inr y) → refl }) _
        ∙ funExt⁻ (K .F-id) _
      Laws.lmap-seq laws₀ {x = (A , F)} {x' = (A' , F')} {x'' = (A'' , F'')} {y = (B , H)}
                          (f₁ , f₂) (g₁ , g₂) h = funExt λ (d , t) →
          cong (K .F-hom _) (cong (λ d' → h (d' , t))
            (funExt λ i → funExt λ a → funExt⁻ (N i .F-seq f₂ g₂) (d i a)))
        ∙ Kp K _ (_⊎M_ {F = H} (Gmap {A = A} {A' = A'} g₁) idF ⋆⟨ FUN ⟩
                  _⊎M_ {F = H} (Gmap {A = A'} {A' = A''} f₁) idF)
               (λ W → λ { (inl x) → refl ; (inr y) → refl }) _
        ∙ funExt⁻ (K .F-seq _ _) _
      Laws.rmap-seq laws₀ {x = (A , F)} {y = (B , H)} {y' = (B' , H')} {y'' = (B'' , H'')}
                          (f₁ , f₂) (g₁ , g₂) h = funExt λ (d , t) →
          Kp K _ (_⊎M_ {G = G A} idF f₂ ⋆⟨ FUN ⟩ _⊎M_ {G = G A} idF g₂)
               (λ W → λ { (inl x) → refl ; (inr y) → refl }) _
        ∙ funExt⁻ (K .F-seq _ _) _
      Laws.lrmap laws₀ {x = (A , F)} {x' = (A' , F')} {y = (B , H)} {y' = (B' , H')}
                       (f₁ , f₂) (g₁ , g₂) h = funExt λ (d , t) →
        seqEq K (_⊎M_ {G = G A} idF g₂) (_⊎M_ {F = H'} (Gmap {A = A} {A' = A'} f₁) idF)
                (_⊎M_ {F = H} (Gmap {A = A} {A' = A'} f₁) idF) (_⊎M_ {G = G A'} idF g₂)
                (λ W → λ { (inl x) → refl ; (inr y) → refl }) _

      ------------------------------------------------------------------
      -- Δ_{A + δ_(p,s)} F  ≅  Δ_A F × N_(p,s) F

      module _ (s : ⟨ S' p ⟩) where

        open CoprodWith (δ+𝒞 s) using (plus ; plusF)

        Δsplit : (A : ob 𝒜) (F : Fun)
               → Iso (Δ A F × ⟨ N (p , s) .F-ob F ⟩) (Δ (fst (plus (A , F))) F × Unit)
        fun (Δsplit A F) (d₀ , n) =
          (λ j → ⊎.rec (λ q → subst (λ j → ⟨ N j .F-ob F ⟩) q n) (d₀ j)) , tt
        inv (Δsplit A F) (d , _) = (λ j a → d j (inr a)) , d (p , s) (inl refl)
        rightInv (Δsplit A F) (d , _) = ΣPathP (funExt (λ j → funExt λ
          { (inl q) → J (λ j q → subst (λ j → ⟨ N j .F-ob F ⟩) q (d (p , s) (inl refl)) ≡ d j (inl q))
                        (transportRefl _) q
          ; (inr a) → refl }) , refl)
        leftInv (Δsplit A F) (d₀ , n) = ΣPathP (refl , transportRefl n)

        toN : NatIso (Lδ (δ' s) (δ+𝒞 s) L₀ laws₀) (DomCod (N (p , s)) (CodL K))
        isoAt toN (A , F) (B , H) = domIso (invIso (Δsplit B F))
        fun-l toN {a = (A , F)} {a' = (A' , F')} {b = (B , H)} (f₁ , f₂) h = funExt λ (d₀ , n) →
          cong (λ d → K .F-hom (_⊎M_ {F = H} (Gmap {A = A} {A' = A'} f₁) idF) (h (d , tt)))
            (funExt λ j → funExt λ
              { (inl q) → sym (substCommSlice (λ j → ⟨ N j .F-ob F' ⟩) (λ j → ⟨ N j .F-ob F ⟩)
                                 (λ j → N j .F-hom f₂) q n)
              ; (inr a) → refl })
        fun-r toN {a = (A , F)} {b = (B , H)} {b' = (B' , H')} (g₁ , g₂) h = funExt λ (d₀ , n) →
            cong (λ d → K .F-hom k₁ (h (d , tt)))
              (funExt λ j → funExt λ { (inl q) → refl ; (inr a) → refl })
          ∙ Kp K k₁ (_⊎M_ {G = G A} idF g₂) (λ W → λ { (inl x) → refl ; (inr y) → refl }) _
          where
          k₁ : FUN [ G A ⊎F H , G A ⊎F H' ]
          k₁ = _⊎M_ {G A} {G A} {H} {H'} idF (g₂ ⋆⟨ FUN ⟩ idF {H'})

    -- one (p , s): fresh element, then undo the shift and Coyoneda
    perPS : (p : ⟨ P₀ ⟩) (s : ⟨ S' p ⟩)
          → Iso (End (Fr p s)) (Nat (⟦ Γ ⟧m ×F N (p , s)) K)
    perPS p s =
      compIso (fresh (δ' p s) (δ+𝒞 p s) (L₀ p) (laws₀ p))
      (compIso (endCong (toN p s))
               (invIso (CoyShift.coyShift (N (p , s)) K)))

  ----------------------------------------------------------------------
  -- Precomposition with a natural iso of functors

  natPre : (H H' L : Functor FUN (SET ℓ-zero))
           (φ : (F : Fun) → Iso ⟨ H .F-ob F ⟩ ⟨ H' .F-ob F ⟩)
         → (∀ {F F'} (g : FUN [ F , F' ]) x → fun (φ F') (H .F-hom g x) ≡ H' .F-hom g (fun (φ F) x))
         → Iso (Nat H' L) (Nat H L)
  fun (natPre H H' L φ φn) α =
    wedge (λ F x → at α F (fun (φ F) x))
          (λ g → funExt λ x → funExt⁻ (nat α g) _ ∙ cong (at α _) (sym (φn g x)))
  inv (natPre H H' L φ φn) β =
    wedge (λ F y → at β F (inv (φ F) y))
          (λ {F} {F'} g → funExt λ y → funExt⁻ (nat β g) _ ∙ cong (at β F')
             ( sym (leftInv (φ F') _)
             ∙ cong (inv (φ F')) (φn g (inv (φ F) y) ∙ cong (H' .F-hom g) (rightInv (φ F) y))))
  rightInv (natPre H H' L φ φn) β = End≡ λ F → funExt λ x → cong (at β F) (leftInv (φ F) x)
  leftInv (natPre H H' L φ φn) α = End≡ λ F → funExt λ y → cong (at α F) (rightInv (φ F) y)

  unitIso : (L : Functor FUN (SET ℓ-zero)) → Iso (Nat ⟦ Γ ⟧m L) (Nat (⟦ Γ ⟧m ×F UnitF) L)
  unitIso L = invIso (natPre ⟦ Γ ⟧m (⟦ Γ ⟧m ×F UnitF) L
    (λ F → iso (λ x → x , tt) fst (λ _ → refl) (λ _ → refl)) (λ g x → refl))

  -- (Γ ⊗ Δ) F ≅ Γ F × Δ F
  ⊗Iso : (Δ' : Mon) (L : Functor FUN (SET ℓ-zero))
       → Iso (Nat (⟦ Γ ⟧m ×F ⟦ Δ' ⟧m) L) (Nat ⟦ Γ ⊗ Δ' ⟧m L)
  ⊗Iso (mon Q L') L = natPre ⟦ Γ ⊗ mon Q L' ⟧m (⟦ Γ ⟧m ×F ⟦ mon Q L' ⟧m) L
    (λ F → iso (λ h → (λ p → h (inl p)) , (λ q → h (inr q)))
               (λ (a , b) → λ { (inl p) → a p ; (inr q) → b q })
               (λ _ → refl)
               (λ h → funExt λ { (inl p) → refl ; (inr q) → refl }))
    (λ g h → refl)

  ----------------------------------------------------------------------
  -- The key lemma, as in the note:
  --   Coyoneda + shift, split, the F-summand vanishes, split over p,
  --   Π over s, fresh element, undo shift + Coyoneda.

  key : (K : Functor FUN (SET ℓ-zero))
      → Iso (Nat ⟦ Γ ⟧m (appF K))
            (Σ ⟨ P₀ ⟩ λ p → (s : ⟨ S' p ⟩) → Nat ⟦ Γ ⊗ Cont₂.M (R p) s ⟧m K)
  key K =
    Nat ⟦ Γ ⟧m (appF K)
      Iso⟨ unitIso (appF K) ⟩
    Nat (⟦ Γ ⟧m ×F UnitF) (appF K)
      Iso⟨ CoyShift.coyShift UnitF (appF K) ⟩
    End (DomCod UnitF (CodL (appF K)))
      Iso⟨ endCong (domCodCong UnitF (M.toTwo)) ⟩
    End (DomCod UnitF (ΣP (Bool , isSetBool) M.Two))
      Iso⟨ Split.split (Bool , isSetBool) M.Two ⟩
    (Σ Bool λ b → End (DomCod UnitF (M.Two b)))
      Iso⟨ M.dropFalse M.vanish ⟩
    End (DomCod UnitF (ΣP P₀ M.Cod3))
      Iso⟨ Split.split P₀ M.Cod3 ⟩
    (Σ ⟨ P₀ ⟩ λ p → End (DomCod UnitF (M.Cod3 p)))
      Iso⟨ Σ-cong-iso-snd (λ p → compIso (endCong (M.toFr p)) (endΠ ⟨ S' p ⟩ (M.Fr p))) ⟩
    (Σ ⟨ P₀ ⟩ λ p → (s : ⟨ S' p ⟩) → End (M.Fr p s))
      Iso⟨ Σ-cong-iso-snd (λ p → codomainIsoDep λ s →
             compIso (M.perPS p s) (⊗Iso (Cont₂.M (R p) s) K)) ⟩
    (Σ ⟨ P₀ ⟩ λ p → (s : ⟨ S' p ⟩) → Nat ⟦ Γ ⊗ Cont₂.M (R p) s ⟧m K) ∎Iso
    where module M = Middle K

------------------------------------------------------------------------
-- The key lemma, and with it the representation theorem for kind
-- (* → *) → *, without hypotheses.

keyLemma : KeyLemma
keyLemma (mon P₀ R) K = Setup.key P₀ R K

representation₂ : (H J : Cont₂) → Iso (Nat ⟦ H ⟧c ⟦ J ⟧c) (H ⇒ J)
representation₂ = representation keyLemma
