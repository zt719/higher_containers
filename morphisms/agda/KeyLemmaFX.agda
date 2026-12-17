{-# OPTIONS --cubical #-}

-- The X-lemma and the key lemma for kind (∗→∗)→(∗→∗) (Section 5 of
-- the note):
--
--   ∫_{F,X} Γ (F , X) → X  ≅  Γ.PX
--   ∫_{F,X} Γ (F , X) → F (K (F , X))
--     ≅  Σ (p : Γ.P). (s : R_p.S) → ∫_{F,X} (Γ ⊗ R_p.M s) (F , X) → K (F , X)
--
-- The proof is that of KeyLemma, on 𝔻 = (Set → Set) × Set instead of
-- Set → Set.  The representing object of Coyoneda is now the pair
--
--   G_A = (Σ p. (Σ s. A (p , s)) → - , Γ.PX)
--
-- so the shift also adds the positions of X to X.

module KeyLemmaFX where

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
open import Cubical.Data.Sum.Properties using (isSet⊎)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Constructions.BinProduct using (_×C_)

open import Ends
open import Categories using (Fun ; FUN ; FUN-initial ; _⊎F_ ; FAM ; FAM-initial ; δ ; δ-rep ; δ+)
open import Cont2FX
open import KeyLemma using (idF ; inrF ; caseF ; FUN≡) renaming (_⊎M_ to _⊎MF_)
open import Shift using (_×F_)
open import Sums using (ΣP ; substΣ≡)
open import Facts using (ΠP ; endΠ)
open import Param using (NatIso ; endCong)
open import Fresh using (Laws ; Lδ ; fresh)
open import Shift using (CoprodWith ; module CoprodWith)

open Category hiding (_∘_)
open Functor
open Iso
open Prof
open NatIso

------------------------------------------------------------------------
-- Maps in 𝔻

idD : {ρ : Ob} → 𝔻 [ ρ , ρ ]
idD {ρ} = 𝔻 .id {ρ}

_⊎D_ : Ob → Ob → Ob
(G , B) ⊎D (F , X) = (G ⊎F F) , ((⟨ B ⟩ ⊎ ⟨ X ⟩) , isSet⊎ (str B) (str X))

inlD : {c ρ : Ob} → 𝔻 [ c , c ⊎D ρ ]
inlD {G , B} {F , X} = wedge (λ Y → inl) (λ f → refl) ,, inl

inrD : {c ρ : Ob} → 𝔻 [ ρ , c ⊎D ρ ]
inrD {G , B} {F , X} = inrF {G} {F} ,, inr

_⊎M_ : {c c' ρ ρ' : Ob} → 𝔻 [ c , c' ] → 𝔻 [ ρ , ρ' ] → 𝔻 [ c ⊎D ρ , c' ⊎D ρ' ]
_⊎M_ {G , B} {G' , B'} {F , X} {F' , X'} (α ,, a) (β ,, b) = _⊎MF_ {G} {G'} {F} {F'} α β ,, ⊎.map a b

caseD : {c ρ z : Ob} → 𝔻 [ c , z ] → 𝔻 [ ρ , z ] → 𝔻 [ c ⊎D ρ , z ]
caseD {G , B} {F , X} {Z , W} (α ,, a) (β ,, b) = caseF {G} {F} {Z} α β ,, ⊎.rec a b

𝔻≡ : {ρ σ : Ob} {α β : 𝔻 [ ρ , σ ]}
   → (∀ Y v → at (nt α) Y v ≡ at (nt β) Y v) → (∀ x → fn α x ≡ fn β x) → α ≡ β
𝔻≡ p q = cong₂ _,,_ (FUN≡ p) (funExt q)

seq₂ : (H : Functor 𝔻 (SET ℓ-zero)) {X Y Z : Ob} (f : 𝔻 [ X , Y ]) (g : 𝔻 [ Y , Z ])
       (v : ⟨ H .F-ob X ⟩) → H .F-hom g (H .F-hom f v) ≡ H .F-hom (f ⋆⟨ 𝔻 ⟩ g) v
seq₂ H f g v = sym (funExt⁻ (H .F-seq f g) v)

seqEq : (H : Functor 𝔻 (SET ℓ-zero)) {X Y Y' Z : Ob}
        (f : 𝔻 [ X , Y ]) (g : 𝔻 [ Y , Z ]) (f' : 𝔻 [ X , Y' ]) (g' : 𝔻 [ Y' , Z ])
      → (∀ W w → at (nt g) W (at (nt f) W w) ≡ at (nt g') W (at (nt f') W w))
      → (∀ x → fn g (fn f x) ≡ fn g' (fn f' x))
      → (v : ⟨ H .F-ob X ⟩) → H .F-hom g (H .F-hom f v) ≡ H .F-hom g' (H .F-hom f' v)
seqEq H f g f' g' e₁ e₂ v =
  seq₂ H f g v ∙ cong (λ k → H .F-hom k v) (𝔻≡ e₁ e₂) ∙ sym (seq₂ H f' g' v)

Kp : (H : Functor 𝔻 (SET ℓ-zero)) {X Y : Ob} (k k' : 𝔻 [ X , Y ])
   → (∀ W w → at (nt k) W w ≡ at (nt k') W w) → (∀ x → fn k x ≡ fn k' x)
   → (z : ⟨ H .F-ob X ⟩) → H .F-hom k z ≡ H .F-hom k' z
Kp H k k' e₁ e₂ z = cong (λ k'' → H .F-hom k'' z) (𝔻≡ {α = k} {β = k'} e₁ e₂)

------------------------------------------------------------------------
-- The setting

module Setup (P₀ : hSet ℓ-zero) (R : ⟨ P₀ ⟩ → Cont) (PX₀ : hSet ℓ-zero) where

  Γ : Mon
  Γ = mon P₀ R PX₀

  S' : ⟨ P₀ ⟩ → hSet ℓ-zero
  S' p = Cont.S (R p)

  𝕀 : hSet ℓ-zero
  𝕀 = (Σ ⟨ P₀ ⟩ λ p → ⟨ S' p ⟩) , isSetΣ (str P₀) (λ p → str (S' p))

  N : ⟨ 𝕀 ⟩ → Functor 𝔻 (SET ℓ-zero)
  N (p , s) = ⟦ Cont.M (R p) s ⟧m

  𝒜 : Category (ℓ-suc ℓ-zero) ℓ-zero
  𝒜 = FAM 𝕀

  𝒞 : Category (ℓ-suc ℓ-zero) (ℓ-suc ℓ-zero)
  𝒞 = 𝒜 ×C 𝔻

  NF : Ob → ob 𝒜
  NF ρ i = N i .F-ob ρ

  ΣA : ob 𝒜 → ⟨ P₀ ⟩ → hSet ℓ-zero
  ΣA A p = (Σ ⟨ S' p ⟩ λ s → ⟨ A (p , s) ⟩) , isSetΣ (str (S' p)) (λ s → str (A (p , s)))

  G : ob 𝒜 → Fun
  G A = ΣF P₀ λ p → SET ℓ-zero [ ΣA A p ,-]

  -- the representing object of Γ, refined by shapes
  GE : ob 𝒜 → Ob
  GE A = G A , PX₀

  Gmap : {A A' : ob 𝒜} → 𝒜 [ A' , A ] → 𝔻 [ GE A , GE A' ]
  Gmap f = wedge (λ X (p , h) → p , λ (s , a) → h (s , f (p , s) a)) (λ g → refl) ,, λ x → x

  Δ : ob 𝒜 → Ob → Type
  Δ A ρ = 𝒜 [ A , NF ρ ]

  ΔA : {A A' : ob 𝒜} {ρ : Ob} → 𝒜 [ A , A' ] → Δ A' ρ → Δ A ρ
  ΔA f d i a = d i (f i a)

  ΔF : {A : ob 𝒜} {ρ ρ' : Ob} → 𝔻 [ ρ , ρ' ] → Δ A ρ → Δ A ρ'
  ΔF g d i a = N i .F-hom g (d i a)

  ----------------------------------------------------------------------
  -- Profunctors on 𝒞

  DomCod : (E : Functor 𝔻 (SET ℓ-zero)) → Prof 𝒞 ℓ-zero → Prof 𝒞 ℓ-zero
  P (DomCod E Cod) (A⁻ , ρ⁻) (A⁺ , ρ⁺) = Δ A⁺ ρ⁻ × ⟨ E .F-ob ρ⁻ ⟩ → P Cod (A⁻ , ρ⁻) (A⁺ , ρ⁺)
  isSetP (DomCod E Cod) = isSetΠ λ _ → isSetP Cod
  lmap (DomCod E Cod) {y = (A⁺ , _)} (fA , fρ) h (d , e) =
    lmap Cod (fA , fρ) (h (ΔF {A = A⁺} fρ d , E .F-hom fρ e))
  rmap (DomCod E Cod) {x = (_ , ρ⁻)} {y = (A , _)} {y' = (A' , _)} (gA , gρ) h (d , e) =
    rmap Cod (gA , gρ) (h (ΔA {A = A} {A' = A'} {ρ = ρ⁻} gA d , e))

  -- L (G_{A⁻} + ρ⁺)
  CodL : Functor 𝔻 (SET ℓ-zero) → Prof 𝒞 ℓ-zero
  P (CodL L) (A⁻ , ρ⁻) (A⁺ , ρ⁺) = ⟨ L .F-ob (GE A⁻ ⊎D ρ⁺) ⟩
  isSetP (CodL L) = str (L .F-ob _)
  lmap (CodL L) {x = (A , _)} {x' = (A' , _)} {y = (_ , ρ⁺)} (fA , fρ) =
    L .F-hom (_⊎M_ {GE A} {GE A'} {ρ⁺} {ρ⁺} (Gmap {A = A} {A' = A'} fA) (idD {ρ⁺}))
  rmap (CodL L) {x = (A , _)} {y = (_ , ρ)} {y' = (_ , ρ')} (gA , gρ) =
    L .F-hom (_⊎M_ {GE A} {GE A} {ρ} {ρ'} (idD {GE A}) gρ)

  ----------------------------------------------------------------------
  -- Coyoneda and shift, in one step:
  --
  --   ∫_ρ Γ ρ × E ρ → L ρ  ≅  ∫_{A,ρ} Δ_A ρ × E ρ → L (G_A + ρ)

  module CoyShift (E L : Functor 𝔻 (SET ℓ-zero)) where

    ιD : (A : ob 𝒜) (ρ : Ob) → 𝔻 [ ρ , GE A ⊎D ρ ]
    ιD A ρ = inrD {GE A} {ρ}

    id⊎ : (A : ob 𝒜) {ρ ρ' : Ob} → 𝔻 [ ρ , ρ' ] → 𝔻 [ GE A ⊎D ρ , GE A ⊎D ρ' ]
    id⊎ A {ρ} {ρ'} g = _⊎M_ {GE A} {GE A} {ρ} {ρ'} (idD {GE A}) g

    G⊎ : {A A' : ob 𝒜} → 𝒜 [ A , A' ] → (ρ : Ob) → 𝔻 [ GE A' ⊎D ρ , GE A ⊎D ρ ]
    G⊎ {A} {A'} f ρ = _⊎M_ {GE A'} {GE A} {ρ} {ρ} (Gmap {A'} {A} f) (idD {ρ})

    -- the generic element of Γ (G_A + ρ)
    γ : (A : ob 𝒜) (ρ : Ob) → Δ A ρ → ⟨ ⟦ Γ ⟧m .F-ob (GE A ⊎D ρ) ⟩
    γ A ρ d (inl x) = inl x
    γ A ρ d (inr p) = inl (p , λ (s , a) → s , N (p , s) .F-hom (ιD A ρ) (d (p , s) a))

    shift-eq : (H : Functor 𝔻 (SET ℓ-zero)) {A A' : ob 𝒜} {ρ ρ' : Ob}
               (fA : 𝒜 [ A , A' ]) (fρ : 𝔻 [ ρ , ρ' ]) (y : ⟨ H .F-ob ρ ⟩)
             → H .F-hom (id⊎ A fρ) (H .F-hom (ιD A ρ) y)
             ≡ H .F-hom (G⊎ {A} {A'} fA ρ') (H .F-hom (ιD A' ρ') (H .F-hom fρ y))
    shift-eq H {A} {A'} {ρ} {ρ'} fA fρ y =
        seqEq H {ρ} {GE A ⊎D ρ} {GE A' ⊎D ρ'} {GE A ⊎D ρ'}
              (ιD A ρ) (id⊎ A fρ) (fρ ⋆⟨ 𝔻 ⟩ ιD A' ρ') (G⊎ {A} {A'} fA ρ')
              (λ W w → refl) (λ x → refl) y
      ∙ cong (H .F-hom (G⊎ {A} {A'} fA ρ')) (sym (seq₂ H {ρ} {ρ'} {GE A' ⊎D ρ'} fρ (ιD A' ρ') y))

    module _ (α : Nat (⟦ Γ ⟧m ×F E) L) where

      fwd-at : (A : ob 𝒜) (ρ : Ob) → Δ A ρ × ⟨ E .F-ob ρ ⟩ → ⟨ L .F-ob (GE A ⊎D ρ) ⟩
      fwd-at A ρ (d , e) = at α (GE A ⊎D ρ) (γ A ρ d , E .F-hom (ιD A ρ) e)

      fwd-nat : {A A' : ob 𝒜} {ρ ρ' : Ob} (fA : 𝒜 [ A , A' ]) (fρ : 𝔻 [ ρ , ρ' ])
                (d' : Δ A' ρ) (e : ⟨ E .F-ob ρ ⟩)
              → L .F-hom (id⊎ A fρ) (fwd-at A ρ (ΔA {A} {A'} {ρ} fA d' , e))
              ≡ L .F-hom (G⊎ {A} {A'} fA ρ') (fwd-at A' ρ' (ΔF {A'} {ρ} {ρ'} fρ d' , E .F-hom fρ e))
      fwd-nat {A} {A'} {ρ} {ρ'} fA fρ d' e =
          funExt⁻ (nat α (id⊎ A fρ)) _
        ∙ cong (at α (GE A ⊎D ρ'))
            (ΣPathP ( funExt (λ { (inl x) → refl
                                ; (inr p) → cong inl (ΣPathP (refl , funExt λ (s , a) →
                                    ΣPathP (refl , shift-eq (N (p , s)) {A} {A'} {ρ} {ρ'} fA fρ
                                                     (d' (p , s) (fA (p , s) a))))) })
                    , shift-eq E {A} {A'} {ρ} {ρ'} fA fρ e))
        ∙ sym (funExt⁻ (nat α (G⊎ {A} {A'} fA ρ')) _)

    fwd : Nat (⟦ Γ ⟧m ×F E) L → End (DomCod E (CodL L))
    fwd α = wedge (λ (A , ρ) → fwd-at α A ρ)
                  (λ {(A , ρ)} {(A' , ρ')} (fA , fρ) → funExt λ (d' , e) →
                     fwd-nat α {A} {A'} {ρ} {ρ'} fA fρ d' e)

    ------------------------------------------------------------------
    -- Backwards

    idA : (A : ob 𝒜) → 𝒜 [ A , A ]
    idA A = 𝒜 .id {A}

    Ng : {ρ ρ' : Ob} → 𝔻 [ ρ , ρ' ] → 𝒜 [ NF ρ , NF ρ' ]
    Ng g i = N i .F-hom g

    u : (ρ : Ob) → ⟨ ⟦ Γ ⟧m .F-ob ρ ⟩ → 𝔻 [ GE (NF ρ) , ρ ]
    u ρ γ₀ =
        wedge (λ Y (p , h) → fst ρ .F-hom {ΣA (NF ρ) p} {Y} h (γ₀ (inr p)))
              (λ {Y} {Z} g → funExt λ (p , h) →
                 sym (funExt⁻ (fst ρ .F-seq {ΣA (NF ρ) p} {Y} {Z} h g) (γ₀ (inr p))))
      ,, λ x → γ₀ (inl x)

    cu : (ρ : Ob) → ⟨ ⟦ Γ ⟧m .F-ob ρ ⟩ → 𝔻 [ GE (NF ρ) ⊎D ρ , ρ ]
    cu ρ γ₀ = caseD {GE (NF ρ)} {ρ} {ρ} (u ρ γ₀) (idD {ρ})

    module _ (β : End (DomCod E (CodL L))) where

      bwd-at : (ρ : Ob) → ⟨ (⟦ Γ ⟧m ×F E) .F-ob ρ ⟩ → ⟨ L .F-ob ρ ⟩
      bwd-at ρ (γ₀ , e) = L .F-hom (cu ρ γ₀) (at β (NF ρ , ρ) (idA (NF ρ) , e))

      module W {ρ ρ' : Ob} (g : 𝔻 [ ρ , ρ' ]) (e : ⟨ E .F-ob ρ ⟩) where

        b₁ = at β (NF ρ , ρ) (idA (NF ρ) , e)
        b₂ = at β (NF ρ , ρ') (Ng g , E .F-hom g e)
        b₃ = at β (NF ρ' , ρ') (idA (NF ρ') , E .F-hom g e)

        W₁ : L .F-hom (id⊎ (NF ρ) g) b₁ ≡ L .F-hom (G⊎ {NF ρ} {NF ρ} (idA (NF ρ)) ρ') b₂
        W₁ = funExt⁻ (nat β {NF ρ , ρ} {NF ρ , ρ'} (idA (NF ρ) , g)) (idA (NF ρ) , e)

        W₂ : L .F-hom (id⊎ (NF ρ) (idD {ρ'})) b₂
           ≡ L .F-hom (G⊎ {NF ρ} {NF ρ'} (Ng g) ρ')
               (at β (NF ρ' , ρ') (ΔF {NF ρ'} {ρ'} {ρ'} (idD {ρ'}) (idA (NF ρ')) ,
                                    E .F-hom (idD {ρ'}) (E .F-hom g e)))
        W₂ = funExt⁻ (nat β {NF ρ , ρ'} {NF ρ' , ρ'} (Ng g , idD {ρ'}))
                     (idA (NF ρ') , E .F-hom g e)

        b₃' : at β (NF ρ' , ρ') (ΔF {NF ρ'} {ρ'} {ρ'} (idD {ρ'}) (idA (NF ρ')) ,
                                  E .F-hom (idD {ρ'}) (E .F-hom g e)) ≡ b₃
        b₃' = cong (at β (NF ρ' , ρ'))
                (ΣPathP ( funExt (λ i → funExt λ a → funExt⁻ (N i .F-id) a)
                        , funExt⁻ (E .F-id) (E .F-hom g e)))

        id⊎id : L .F-hom (id⊎ (NF ρ) (idD {ρ'})) b₂ ≡ b₂
        id⊎id = Kp L (id⊎ (NF ρ) (idD {ρ'})) idD
                  (λ Y → λ { (inl _) → refl ; (inr _) → refl })
                  (λ { (inl _) → refl ; (inr _) → refl }) b₂
              ∙ funExt⁻ (L .F-id) b₂

      module _ {ρ ρ' : Ob} (g : 𝔻 [ ρ , ρ' ]) (γ₀ : ⟨ ⟦ Γ ⟧m .F-ob ρ ⟩) (e : ⟨ E .F-ob ρ ⟩) where
        open W g e

        bwd-nat : L .F-hom g (bwd-at ρ (γ₀ , e))
                ≡ bwd-at ρ' (⟦ Γ ⟧m .F-hom g γ₀ , E .F-hom g e)
        bwd-nat =
            seq₂ L (cu ρ γ₀) g b₁
          ∙ Kp L (cu ρ γ₀ ⋆⟨ 𝔻 ⟩ g)
                 (id⊎ (NF ρ) g ⋆⟨ 𝔻 ⟩ caseD {GE (NF ρ)} {ρ'} {ρ'} (u ρ γ₀ ⋆⟨ 𝔻 ⟩ g) idD)
                 (λ Y → λ { (inl _) → refl ; (inr _) → refl })
                 (λ { (inl _) → refl ; (inr _) → refl }) b₁
          ∙ sym (seq₂ L (id⊎ (NF ρ) g) (caseD {GE (NF ρ)} {ρ'} {ρ'} (u ρ γ₀ ⋆⟨ 𝔻 ⟩ g) idD) b₁)
          ∙ cong (L .F-hom (caseD {GE (NF ρ)} {ρ'} {ρ'} (u ρ γ₀ ⋆⟨ 𝔻 ⟩ g) idD))
              ( W₁
              ∙ cong (L .F-hom (G⊎ {NF ρ} {NF ρ} (idA (NF ρ)) ρ')) (sym id⊎id ∙ W₂)
              ∙ cong (λ b → L .F-hom (G⊎ {NF ρ} {NF ρ} (idA (NF ρ)) ρ')
                              (L .F-hom (G⊎ {NF ρ} {NF ρ'} (Ng g) ρ') b)) b₃')
          ∙ cong (L .F-hom (caseD {GE (NF ρ)} {ρ'} {ρ'} (u ρ γ₀ ⋆⟨ 𝔻 ⟩ g) idD))
              (seq₂ L (G⊎ {NF ρ} {NF ρ'} (Ng g) ρ') (G⊎ {NF ρ} {NF ρ} (idA (NF ρ)) ρ') b₃)
          ∙ seq₂ L (G⊎ {NF ρ} {NF ρ'} (Ng g) ρ' ⋆⟨ 𝔻 ⟩ G⊎ {NF ρ} {NF ρ} (idA (NF ρ)) ρ')
                   (caseD {GE (NF ρ)} {ρ'} {ρ'} (u ρ γ₀ ⋆⟨ 𝔻 ⟩ g) idD) b₃
          ∙ Kp L ((G⊎ {NF ρ} {NF ρ'} (Ng g) ρ' ⋆⟨ 𝔻 ⟩ G⊎ {NF ρ} {NF ρ} (idA (NF ρ)) ρ')
                    ⋆⟨ 𝔻 ⟩ caseD {GE (NF ρ)} {ρ'} {ρ'} (u ρ γ₀ ⋆⟨ 𝔻 ⟩ g) idD)
                 (cu ρ' (⟦ Γ ⟧m .F-hom g γ₀))
                 (λ Y → λ { (inl (p , h)) →
                              cong (at (nt g) Y)
                                (funExt⁻ (fst ρ .F-seq {ΣA (NF ρ) p} {ΣA (NF ρ') p} {Y}
                                            (λ (s , a) → s , N (p , s) .F-hom g a) h) (γ₀ (inr p)))
                            ∙ sym (funExt⁻ (nat (nt g) {ΣA (NF ρ') p} {Y} h)
                                     (fst ρ .F-hom {ΣA (NF ρ) p} {ΣA (NF ρ') p}
                                        (λ (s , a) → s , N (p , s) .F-hom g a) (γ₀ (inr p))))
                          ; (inr _) → refl })
                 (λ { (inl _) → refl ; (inr _) → refl }) b₃

    bwd : End (DomCod E (CodL L)) → Nat (⟦ Γ ⟧m ×F E) L
    bwd β = wedge (bwd-at β) (λ g → funExt λ (γ₀ , e) → bwd-nat β g γ₀ e)

    bwd-fwd : (α : Nat (⟦ Γ ⟧m ×F E) L) → bwd (fwd α) ≡ α
    bwd-fwd α = End≡ λ ρ → funExt λ (γ₀ , e) →
        funExt⁻ (nat α (cu ρ γ₀)) _
      ∙ cong (at α ρ)
          (ΣPathP ( funExt (λ { (inl x) → refl
                              ; (inr p) →
                                  cong (λ h → fst ρ .F-hom {ΣA (NF ρ) p} {ΣA (NF ρ) p} h (γ₀ (inr p)))
                                       (funExt λ (s , a) → ΣPathP (refl , back {ρ} {γ₀} (N (p , s)) a))
                                ∙ funExt⁻ (fst ρ .F-id) (γ₀ (inr p)) })
                  , back {ρ} {γ₀} E e))
      where
      back : {ρ : Ob} {γ₀ : ⟨ ⟦ Γ ⟧m .F-ob ρ ⟩} (H : Functor 𝔻 (SET ℓ-zero)) (v : ⟨ H .F-ob ρ ⟩)
           → H .F-hom (cu ρ γ₀) (H .F-hom (ιD (NF ρ) ρ) v) ≡ v
      back {ρ} {γ₀} H v =
          seq₂ H (ιD (NF ρ) ρ) (cu ρ γ₀) v
        ∙ Kp H (ιD (NF ρ) ρ ⋆⟨ 𝔻 ⟩ cu ρ γ₀) idD (λ Y w → refl) (λ x → refl) v
        ∙ funExt⁻ (H .F-id) v

    fwd-bwd : (β : End (DomCod E (CodL L))) → fwd (bwd β) ≡ β
    fwd-bwd β = End≡ λ (A , ρ) → funExt λ (d , e) → main A ρ d e
      where
      module _ (A : ob 𝒜) (ρ : Ob) (d : Δ A ρ) (e : ⟨ E .F-ob ρ ⟩) where
        ρ'' = GE A ⊎D ρ
        γ' = γ A ρ d
        open W β (ιD A ρ) e

        k : 𝔻 [ GE (NF ρ) ⊎D ρ'' , ρ'' ]
        k = caseD {GE (NF ρ)} {ρ''} {ρ''} (Gmap {NF ρ} {A} d ⋆⟨ 𝔻 ⟩ inlD {GE A} {ρ}) idD

        Q : 𝔻 [ GE (NF ρ'') ⊎D ρ'' , GE (NF ρ) ⊎D ρ'' ]
        Q = G⊎ {NF ρ} {NF ρ''} (Ng (ιD A ρ)) ρ'' ⋆⟨ 𝔻 ⟩ G⊎ {NF ρ} {NF ρ} (idA (NF ρ)) ρ''

        Wa : L .F-hom (id⊎ A (idD {ρ})) (at β (A , ρ) (d , e))
           ≡ L .F-hom (G⊎ {A} {NF ρ} d ρ)
               (at β (NF ρ , ρ) (ΔF {NF ρ} {ρ} {ρ} (idD {ρ}) (idA (NF ρ)) , E .F-hom (idD {ρ}) e))
        Wa = funExt⁻ (nat β {A , ρ} {NF ρ , ρ} (d , idD {ρ})) (idA (NF ρ) , e)

        Wa' : at β (A , ρ) (d , e) ≡ L .F-hom (G⊎ {A} {NF ρ} d ρ) b₁
        Wa' = sym ( Kp L (id⊎ A (idD {ρ})) idD
                       (λ Y → λ { (inl _) → refl ; (inr _) → refl })
                       (λ { (inl _) → refl ; (inr _) → refl }) (at β (A , ρ) (d , e))
                  ∙ funExt⁻ (L .F-id) (at β (A , ρ) (d , e)))
            ∙ Wa
            ∙ cong (λ b → L .F-hom (G⊎ {A} {NF ρ} d ρ) (at β (NF ρ , ρ) b))
                (ΣPathP ( funExt (λ i → funExt λ a → funExt⁻ (N i .F-id) a)
                        , funExt⁻ (E .F-id) e))

        main : fwd-at (bwd β) A ρ (d , e) ≡ at β (A , ρ) (d , e)
        main =
            Kp L (cu ρ'' γ') (Q ⋆⟨ 𝔻 ⟩ k)
                 (λ Y → λ { (inl (p , h)) → refl ; (inr _) → refl })
                 (λ { (inl _) → refl ; (inr _) → refl }) b₃
          ∙ sym (seq₂ L Q k b₃)
          ∙ cong (L .F-hom k)
              ( sym (seq₂ L (G⊎ {NF ρ} {NF ρ''} (Ng (ιD A ρ)) ρ'') (G⊎ {NF ρ} {NF ρ} (idA (NF ρ)) ρ'') b₃)
              ∙ cong (L .F-hom (G⊎ {NF ρ} {NF ρ} (idA (NF ρ)) ρ''))
                  ( cong (L .F-hom (G⊎ {NF ρ} {NF ρ''} (Ng (ιD A ρ)) ρ'')) (sym b₃')
                  ∙ sym W₂ ∙ id⊎id)
              ∙ sym W₁)
          ∙ seq₂ L (id⊎ (NF ρ) (ιD A ρ)) k b₁
          ∙ Kp L (id⊎ (NF ρ) (ιD A ρ) ⋆⟨ 𝔻 ⟩ k) (G⊎ {A} {NF ρ} d ρ)
                 (λ Y → λ { (inl _) → refl ; (inr _) → refl })
                 (λ { (inl _) → refl ; (inr _) → refl }) b₁
          ∙ sym Wa'

    coyShift : Iso (Nat (⟦ Γ ⟧m ×F E) L) (End (DomCod E (CodL L)))
    fun coyShift = fwd
    inv coyShift = bwd
    rightInv coyShift = fwd-bwd
    leftInv coyShift = bwd-fwd

  ----------------------------------------------------------------------
  -- Splitting

  UnitF : Functor 𝔻 (SET ℓ-zero)
  F-ob UnitF _ = Unit , isSetUnit
  F-hom UnitF _ x = x
  F-id UnitF = refl
  F-seq UnitF _ _ = refl

  O : ob 𝒜
  O = fst (FAM-initial 𝕀)

  !A : (A : ob 𝒜) → 𝒜 [ O , A ]
  !A A = fst (snd (FAM-initial 𝕀) A)

  𝟙D : Ob
  𝟙D = fst 𝔻-terminal

  !D : (ρ : Ob) → 𝔻 [ ρ , 𝟙D ]
  !D ρ = fst (snd 𝔻-terminal ρ)

  𝟘D : Ob
  𝟘D = fst FUN-initial , (⊥ , isProp→isSet isProp⊥)

  isPropΔO : (ρ : Ob) → isProp (Δ O ρ)
  isPropΔO ρ d d' = funExt λ i → funExt λ ()

  module Split (T : hSet ℓ-zero) (L : ⟨ T ⟩ → Prof 𝒞 ℓ-zero) where

    private
      Q = DomCod UnitF (ΣP T L)

      Rf : (x y : ob 𝒞) → ⟨ T ⟩ → Type
      Rf x y t = P (L t) x y

    module _ (α : End Q) where

      tag : (A : ob 𝒜) (ρ : Ob) → Δ A ρ → ⟨ T ⟩
      tag A ρ d = fst (at α (A , ρ) (d , tt))

      t₀ : ⟨ T ⟩
      t₀ = tag O 𝟙D (!A (NF 𝟙D))

      τ : (A : ob 𝒜) (ρ : Ob) (d : Δ A ρ) → tag A ρ d ≡ t₀
      τ A ρ d =
          cong (tag A ρ) (funExt λ i → funExt λ a → sym (funExt⁻ (N i .F-id) (d i a)))
        ∙ sym (cong fst (funExt⁻ (nat α {O , ρ} {A , ρ} (!A A , idD {ρ})) (d , tt)))
        ∙ cong fst (funExt⁻ (nat α {O , ρ} {O , 𝟙D} (𝒜 .id {O} , !D ρ)) (ΔA {O} {A} {ρ} (!A A) d , tt))
        ∙ cong (tag O 𝟙D) (isPropΔO 𝟙D _ _)

      cmp : (A : ob 𝒜) (ρ : Ob) → Δ A ρ × Unit → Rf (A , ρ) (A , ρ) t₀
      cmp A ρ (d , _) = subst (Rf (A , ρ) (A , ρ)) (τ A ρ d) (snd (at α (A , ρ) (d , tt)))

      cmp-nat : {x y : ob 𝒞} (f : 𝒞 [ x , y ]) (d' : Δ (fst y) (snd x))
              → rmap (L t₀) f (cmp (fst x) (snd x) (ΔA {fst x} {fst y} {snd x} (fst f) d' , tt))
              ≡ lmap (L t₀) f (cmp (fst y) (snd y) (ΔF {fst y} {snd x} {snd y} (snd f) d' , tt))
      cmp-nat {x} {y} f d' =
          sym (substCommSlice (Rf x x) (Rf x y) (λ t → rmap (L t) f) (τ _ _ _) _)
        ∙ substΣ≡ (str T) (Rf x y) (funExt⁻ (nat α f) (d' , tt)) (τ _ _ _) (τ _ _ _)
        ∙ substCommSlice (Rf y y) (Rf x y) (λ t → lmap (L t) f) (τ _ _ _) _

    split : Iso (End Q) (Σ ⟨ T ⟩ λ t → End (DomCod UnitF (L t)))
    fun split α = t₀ α , wedge (λ (A , ρ) → cmp α A ρ)
                               (λ {x} {y} f → funExt λ (d' , _) → cmp-nat α {x} {y} f d')
    inv split (t , β) = wedge (λ x de → t , at β x de)
                              (λ f → funExt λ de → cong (t ,_) (funExt⁻ (nat β f) de))
    rightInv split (t , β) = ΣPathP
      ( refl
      , End≡ λ (A , ρ) → funExt λ (d , _) →
          cong (λ q → subst (Rf (A , ρ) (A , ρ)) q (at β (A , ρ) (d , tt))) (str T _ _ _ refl)
        ∙ transportRefl (at β (A , ρ) (d , tt)))
    leftInv split α = End≡ λ (A , ρ) → funExt λ (d , _) →
      ΣPathP ( sym (τ α A ρ d)
             , symP (subst-filler (Rf (A , ρ) (A , ρ)) (τ α A ρ d) (snd (at α (A , ρ) (d , tt)))))

  domCodCong : (E : Functor 𝔻 (SET ℓ-zero)) {Cod Cod' : Prof 𝒞 ℓ-zero}
             → NatIso Cod Cod' → NatIso (DomCod E Cod) (DomCod E Cod')
  isoAt (domCodCong E φ) a b = codomainIso (isoAt φ a b)
  fun-l (domCodCong E φ) f h = funExt λ de → fun-l φ f _
  fun-r (domCodCong E φ) f h = funExt λ de → fun-r φ f _

  dropFalse : {B : Bool → Type (ℓ-suc ℓ-zero)} → (B false → ⊥) → Iso (Σ Bool B) (B true)
  fun (dropFalse h) (true , b) = b
  fun (dropFalse h) (false , b) = ⊥.rec (h b)
  inv (dropFalse h) b = true , b
  rightInv (dropFalse h) b = refl
  leftInv (dropFalse h) (true , b) = refl
  leftInv (dropFalse h) (false , b) = ⊥.rec (h b)

  ----------------------------------------------------------------------
  -- The middle steps for a target F (K (F , X))

  module MiddleF (K : Functor 𝔻 (SET ℓ-zero)) where

    Cod3 : ⟨ P₀ ⟩ → Prof 𝒞 ℓ-zero
    P (Cod3 p) (A⁻ , ρ⁻) (A⁺ , ρ⁺) = ⟨ ΣA A⁻ p ⟩ → ⟨ K .F-ob (GE A⁻ ⊎D ρ⁺) ⟩
    isSetP (Cod3 p) = isSetΠ λ _ → str (K .F-ob _)
    lmap (Cod3 p) {x = (A , _)} {x' = (A' , _)} {y = (_ , ρ⁺)} (fA , fρ) h (s , a) =
      K .F-hom (_⊎M_ {GE A} {GE A'} {ρ⁺} {ρ⁺} (Gmap {A = A} {A' = A'} fA) (idD {ρ⁺})) (h (s , fA (p , s) a))
    rmap (Cod3 p) {x = (A , _)} {y = (_ , ρ)} {y' = (_ , ρ')} (gA , gρ) h σ =
      K .F-hom (_⊎M_ {GE A} {GE A} {ρ} {ρ'} (idD {GE A}) gρ) (h σ)

    CodF : Prof 𝒞 ℓ-zero
    P CodF (A⁻ , ρ⁻) (A⁺ , ρ⁺) = ⟨ fst ρ⁺ .F-ob (K .F-ob (GE A⁻ ⊎D ρ⁺)) ⟩
    isSetP CodF {y = (_ , ρ⁺)} = str (fst ρ⁺ .F-ob _)
    lmap CodF {x = (A , _)} {x' = (A' , _)} {y = (_ , ρ⁺)} (fA , fρ) =
      fst ρ⁺ .F-hom (K .F-hom (_⊎M_ {GE A} {GE A'} {ρ⁺} {ρ⁺} (Gmap {A = A} {A' = A'} fA) (idD {ρ⁺})))
    rmap CodF {x = (A , _)} {y = (_ , ρ)} {y' = (_ , ρ')} (gA , gρ) v =
      at (nt gρ) _ (fst ρ .F-hom (K .F-hom (_⊎M_ {GE A} {GE A} {ρ} {ρ'} (idD {GE A}) gρ)) v)

    Two : Bool → Prof 𝒞 ℓ-zero
    Two true = ΣP P₀ Cod3
    Two false = CodF

    toTwo : NatIso (CodL (appFX K)) (ΣP (Bool , isSetBool) Two)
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

    vanish : End (DomCod UnitF CodF) → ⊥
    vanish α = at α (O , 𝟘D) (!A (NF 𝟘D) , tt)

    module _ (p : ⟨ P₀ ⟩) where

      δ' : ⟨ S' p ⟩ → ob 𝒞
      δ' s = δ 𝕀 (p , s) , 𝟘D

      !0 : (ρ : Ob) → 𝔻 [ 𝟘D , ρ ]
      !0 ρ = fst (snd FUN-initial (fst ρ)) ,, λ ()

      !0-unique : {ρ : Ob} (f g : 𝔻 [ 𝟘D , ρ ]) → f ≡ g
      !0-unique {ρ} f g = cong₂ _,,_ (isContr→isProp (snd FUN-initial (fst ρ)) _ _) (funExt λ ())

      L₀ : Prof 𝒞 ℓ-zero
      L₀ = DomCod UnitF (CodL K)

      Fr : ⟨ S' p ⟩ → Prof 𝒞 (ℓ-suc ℓ-zero)
      Fr s = cov (𝒞 [ δ' s ,-]) ⇒P L₀

      toFr : NatIso (DomCod UnitF (Cod3 p)) (ΠP ⟨ S' p ⟩ Fr)
      fun (isoAt toFr (A , ρ) b) h s (c₁ , c₂) de = h de (s , c₁ (p , s) refl)
      inv (isoAt toFr (A , ρ) b) k de (s , a) =
        k s (inv (δ-rep 𝕀 (p , s) A) a , !0 ρ) de
      rightInv (isoAt toFr (A , ρ) b) k = funExt λ s → funExt λ (c₁ , c₂) → funExt λ de →
        cong (λ c → k s c de) (≡-× (leftInv (δ-rep 𝕀 (p , s) A) c₁) (!0-unique _ c₂))
      leftInv (isoAt toFr (A , ρ) b) h = funExt λ de → funExt λ (s , a) →
        cong (λ a' → h de (s , a')) (rightInv (δ-rep 𝕀 (p , s) A) a)
      fun-l toFr f h = refl
      fun-r toFr f h = refl

      δ+𝒞 : (s : ⟨ S' p ⟩) → CoprodWith 𝒞 (δ' s)
      δ+𝒞 s = record
        { plus = λ (A , ρ) → D.plus A , ρ
        ; inl = λ {(A , ρ)} → D.inl {A} , !0 ρ
        ; inr = λ {(A , ρ)} → D.inr {A} , idD {ρ}
        ; case = λ {(A , ρ)} {(Z , H)} (f₁ , f₂) (g₁ , g₂) → D.case {A} {Z} f₁ g₁ , g₂
        ; βl = λ {(A , ρ)} {(Z , H)} (f₁ , f₂) (g₁ , g₂) →
                 ≡-× (D.βl {A} {Z} f₁ g₁) (!0-unique _ _)
        ; βr = λ {(A , ρ)} {(Z , H)} (f₁ , f₂) (g₁ , g₂) →
                 ≡-× (D.βr {A} {Z} f₁ g₁) (𝔻 .⋆IdL g₂)
        ; uniq = λ {(A , ρ)} {(Z , H)} (h₁ , h₂) q r →
            ≡-× (D.uniq {A} {Z} h₁ (cong fst q) (cong fst r)) (sym (𝔻 .⋆IdL h₂) ∙ cong snd r) }
        where module D = CoprodWith (δ+ 𝕀 (p , s))

      ΔF-id : {A : ob 𝒜} {ρ : Ob} (d : Δ A ρ) → ΔF {A} {ρ} {ρ} (idD {ρ}) d ≡ d
      ΔF-id d = funExt λ i → funExt λ a → funExt⁻ (N i .F-id) (d i a)

      laws₀ : Laws L₀
      Laws.lmap-id laws₀ {x = (A , ρ)} {y = (B , H)} h = funExt λ (d , t) →
          cong (K .F-hom _) (cong (λ d' → h (d' , t)) (ΔF-id {B} {ρ} d))
        ∙ Kp K (_⊎M_ {GE A} {GE A} {H} {H} (Gmap {A = A} {A' = A} (𝒜 .id {A})) (idD {H})) idD
               (λ W → λ { (inl _) → refl ; (inr _) → refl })
               (λ { (inl _) → refl ; (inr _) → refl }) _
        ∙ funExt⁻ (K .F-id) _
      Laws.rmap-id laws₀ {x = (A , ρ)} {y = (B , H)} h = funExt λ (d , t) →
          Kp K (_⊎M_ {GE A} {GE A} {H} {H} (idD {GE A}) (idD {H})) idD
               (λ W → λ { (inl _) → refl ; (inr _) → refl })
               (λ { (inl _) → refl ; (inr _) → refl }) _
        ∙ funExt⁻ (K .F-id) _
      Laws.lmap-seq laws₀ {x = (A , ρ)} {x' = (A' , ρ')} {x'' = (A'' , ρ'')} {y = (B , H)}
                          (f₁ , f₂) (g₁ , g₂) h = funExt λ (d , t) →
          cong (K .F-hom _) (cong (λ d' → h (d' , t))
            (funExt λ i → funExt λ a → funExt⁻ (N i .F-seq f₂ g₂) (d i a)))
        ∙ Kp K _ (_⊎M_ {GE A} {GE A'} {H} {H} (Gmap {A = A} {A' = A'} g₁) (idD {H}) ⋆⟨ 𝔻 ⟩
                  _⊎M_ {GE A'} {GE A''} {H} {H} (Gmap {A = A'} {A' = A''} f₁) (idD {H}))
               (λ W → λ { (inl _) → refl ; (inr _) → refl })
               (λ { (inl _) → refl ; (inr _) → refl }) _
        ∙ funExt⁻ (K .F-seq _ _) _
      Laws.rmap-seq laws₀ {x = (A , ρ)} {y = (B , H)} {y' = (B' , H')} {y'' = (B'' , H'')}
                          (f₁ , f₂) (g₁ , g₂) h = funExt λ (d , t) →
          Kp K _ (_⊎M_ {GE A} {GE A} {H} {H'} (idD {GE A}) f₂ ⋆⟨ 𝔻 ⟩
                  _⊎M_ {GE A} {GE A} {H'} {H''} (idD {GE A}) g₂)
               (λ W → λ { (inl _) → refl ; (inr _) → refl })
               (λ { (inl _) → refl ; (inr _) → refl }) _
        ∙ funExt⁻ (K .F-seq _ _) _
      Laws.lrmap laws₀ {x = (A , ρ)} {x' = (A' , ρ')} {y = (B , H)} {y' = (B' , H')}
                       (f₁ , f₂) (g₁ , g₂) h = funExt λ (d , t) →
        seqEq K (_⊎M_ {GE A} {GE A} {H} {H'} (idD {GE A}) g₂)
                (_⊎M_ {GE A} {GE A'} {H'} {H'} (Gmap {A = A} {A' = A'} f₁) (idD {H'}))
                (_⊎M_ {GE A} {GE A'} {H} {H} (Gmap {A = A} {A' = A'} f₁) (idD {H}))
                (_⊎M_ {GE A'} {GE A'} {H} {H'} (idD {GE A'}) g₂)
                (λ W → λ { (inl _) → refl ; (inr _) → refl })
                (λ { (inl _) → refl ; (inr _) → refl }) _

      module _ (s : ⟨ S' p ⟩) where

        open CoprodWith (δ+𝒞 s) using (plus ; plusF)

        Δsplit : (A : ob 𝒜) (ρ : Ob)
               → Iso (Δ A ρ × ⟨ N (p , s) .F-ob ρ ⟩) (Δ (fst (plus (A , ρ))) ρ × Unit)
        fun (Δsplit A ρ) (d₀ , n) =
          (λ j → ⊎.rec (λ q → subst (λ j → ⟨ N j .F-ob ρ ⟩) q n) (d₀ j)) , tt
        inv (Δsplit A ρ) (d , _) = (λ j a → d j (inr a)) , d (p , s) (inl refl)
        rightInv (Δsplit A ρ) (d , _) = ΣPathP (funExt (λ j → funExt λ
          { (inl q) → J (λ j q → subst (λ j → ⟨ N j .F-ob ρ ⟩) q (d (p , s) (inl refl)) ≡ d j (inl q))
                        (transportRefl _) q
          ; (inr a) → refl }) , refl)
        leftInv (Δsplit A ρ) (d₀ , n) = ΣPathP (refl , transportRefl n)

        toN : NatIso (Lδ (δ' s) (δ+𝒞 s) L₀ laws₀) (DomCod (N (p , s)) (CodL K))
        isoAt toN (A , ρ) (B , H) = domIso (invIso (Δsplit B ρ))
        fun-l toN {a = (A , ρ)} {a' = (A' , ρ')} {b = (B , H)} (f₁ , f₂) h = funExt λ (d₀ , n) →
          cong (λ d → K .F-hom (_⊎M_ {GE A} {GE A'} {H} {H} (Gmap {A = A} {A' = A'} f₁) (idD {H})) (h (d , tt)))
            (funExt λ j → funExt λ
              { (inl q) → sym (substCommSlice (λ j → ⟨ N j .F-ob ρ' ⟩) (λ j → ⟨ N j .F-ob ρ ⟩)
                                 (λ j → N j .F-hom f₂) q n)
              ; (inr a) → refl })
        fun-r toN {a = (A , ρ)} {b = (B , H)} {b' = (B' , H')} (g₁ , g₂) h = funExt λ (d₀ , n) →
            cong (λ d → K .F-hom k₁ (h (d , tt)))
              (funExt λ j → funExt λ { (inl q) → refl ; (inr a) → refl })
          ∙ Kp K k₁ (_⊎M_ {GE A} {GE A} {H} {H'} (idD {GE A}) g₂)
               (λ W → λ { (inl _) → refl ; (inr _) → refl })
               (λ { (inl _) → refl ; (inr _) → refl }) _
          where
          k₁ : 𝔻 [ GE A ⊎D H , GE A ⊎D H' ]
          k₁ = _⊎M_ {GE A} {GE A} {H} {H'} (idD {GE A}) (g₂ ⋆⟨ 𝔻 ⟩ idD {H'})

    perPS : (p : ⟨ P₀ ⟩) (s : ⟨ S' p ⟩)
          → Iso (End (Fr p s)) (Nat (⟦ Γ ⟧m ×F N (p , s)) K)
    perPS p s =
      compIso (fresh (δ' p s) (δ+𝒞 p s) (L₀ p) (laws₀ p))
      (compIso (endCong (toN p s))
               (invIso (CoyShift.coyShift (N (p , s)) K)))

  ----------------------------------------------------------------------
  -- The middle steps for a target X

  module MiddleX where

    CodX : Prof 𝒞 ℓ-zero
    P CodX (A⁻ , ρ⁻) (A⁺ , ρ⁺) = ⟨ snd ρ⁺ ⟩
    isSetP CodX {y = (_ , ρ⁺)} = str (snd ρ⁺)
    lmap CodX f v = v
    rmap CodX (gA , gρ) v = fn gρ v

    UnitP : Prof 𝒞 ℓ-zero
    UnitP = constP (Unit , isSetUnit)

    Two : Bool → Prof 𝒞 ℓ-zero
    Two true = ΣP PX₀ (λ _ → UnitP)
    Two false = CodX

    toTwo : NatIso (CodL SndF) (ΣP (Bool , isSetBool) Two)
    fun (isoAt toTwo a b) (inl x) = true , (x , tt)
    fun (isoAt toTwo a b) (inr v) = false , v
    inv (isoAt toTwo a b) (true , (x , _)) = inl x
    inv (isoAt toTwo a b) (false , v) = inr v
    rightInv (isoAt toTwo a b) (true , (x , _)) = refl
    rightInv (isoAt toTwo a b) (false , v) = refl
    leftInv (isoAt toTwo a b) (inl x) = refl
    leftInv (isoAt toTwo a b) (inr v) = refl
    fun-l toTwo f (inl x) = refl
    fun-l toTwo f (inr v) = refl
    fun-r toTwo f (inl x) = refl
    fun-r toTwo f (inr v) = refl

    vanish : End (DomCod UnitF CodX) → ⊥
    vanish α = at α (O , 𝟘D) (!A (NF 𝟘D) , tt)

    isContrUnitEnd : isContr (End (DomCod UnitF UnitP))
    isContrUnitEnd = wedge (λ _ _ → tt) (λ f → refl) , λ α → End≡ λ x → refl

    dropContr : {A : Type} {B : A → Type (ℓ-suc ℓ-zero)} → (∀ a → isContr (B a)) → Iso (Σ A B) A
    fun (dropContr c) = fst
    inv (dropContr c) a = a , fst (c a)
    rightInv (dropContr c) a = refl
    leftInv (dropContr c) (a , b) = ΣPathP (refl , snd (c a) b)

  ----------------------------------------------------------------------
  -- Precomposition with a natural iso of functors

  natPre : (H H' L : Functor 𝔻 (SET ℓ-zero))
           (φ : (ρ : Ob) → Iso ⟨ H .F-ob ρ ⟩ ⟨ H' .F-ob ρ ⟩)
         → (∀ {ρ ρ'} (g : 𝔻 [ ρ , ρ' ]) x → fun (φ ρ') (H .F-hom g x) ≡ H' .F-hom g (fun (φ ρ) x))
         → Iso (Nat H' L) (Nat H L)
  fun (natPre H H' L φ φn) α =
    wedge (λ ρ x → at α ρ (fun (φ ρ) x))
          (λ g → funExt λ x → funExt⁻ (nat α g) _ ∙ cong (at α _) (sym (φn g x)))
  inv (natPre H H' L φ φn) β =
    wedge (λ ρ y → at β ρ (inv (φ ρ) y))
          (λ {ρ} {ρ'} g → funExt λ y → funExt⁻ (nat β g) _ ∙ cong (at β ρ')
             ( sym (leftInv (φ ρ') _)
             ∙ cong (inv (φ ρ')) (φn g (inv (φ ρ) y) ∙ cong (H' .F-hom g) (rightInv (φ ρ) y))))
  rightInv (natPre H H' L φ φn) β = End≡ λ ρ → funExt λ x → cong (at β ρ) (leftInv (φ ρ) x)
  leftInv (natPre H H' L φ φn) α = End≡ λ ρ → funExt λ y → cong (at α ρ) (rightInv (φ ρ) y)

  unitIso : (L : Functor 𝔻 (SET ℓ-zero)) → Iso (Nat ⟦ Γ ⟧m L) (Nat (⟦ Γ ⟧m ×F UnitF) L)
  unitIso L = invIso (natPre ⟦ Γ ⟧m (⟦ Γ ⟧m ×F UnitF) L
    (λ ρ → iso (λ x → x , tt) fst (λ _ → refl) (λ _ → refl)) (λ g x → refl))

  -- (Γ ⊗ Δ) ρ ≅ Γ ρ × Δ ρ
  ⊗Iso : (Δ' : Mon) (L : Functor 𝔻 (SET ℓ-zero))
       → Iso (Nat (⟦ Γ ⟧m ×F ⟦ Δ' ⟧m) L) (Nat ⟦ Γ ⊗ Δ' ⟧m L)
  ⊗Iso (mon Q L' QX) L = natPre ⟦ Γ ⊗ mon Q L' QX ⟧m (⟦ Γ ⟧m ×F ⟦ mon Q L' QX ⟧m) L
    (λ ρ → iso (λ h → (λ { (inl x) → h (inl (inl x)) ; (inr p) → h (inr (inl p)) })
                     , (λ { (inl x) → h (inl (inr x)) ; (inr q) → h (inr (inr q)) }))
               (λ (a , b) → λ { (inl (inl x)) → a (inl x) ; (inl (inr x)) → b (inl x)
                              ; (inr (inl p)) → a (inr p) ; (inr (inr q)) → b (inr q) })
               (λ (a , b) → ΣPathP ( funExt (λ { (inl _) → refl ; (inr _) → refl })
                                   , funExt (λ { (inl _) → refl ; (inr _) → refl })))
               (λ h → funExt λ { (inl (inl _)) → refl ; (inl (inr _)) → refl
                               ; (inr (inl _)) → refl ; (inr (inr _)) → refl }))
    (λ g h → ΣPathP ( funExt (λ { (inl _) → refl ; (inr _) → refl })
                    , funExt (λ { (inl _) → refl ; (inr _) → refl })))

  ----------------------------------------------------------------------
  -- The X-lemma and the key lemma

  xLem : Iso (Nat ⟦ Γ ⟧m SndF) ⟨ PX₀ ⟩
  xLem =
    Nat ⟦ Γ ⟧m SndF
      Iso⟨ unitIso SndF ⟩
    Nat (⟦ Γ ⟧m ×F UnitF) SndF
      Iso⟨ CoyShift.coyShift UnitF SndF ⟩
    End (DomCod UnitF (CodL SndF))
      Iso⟨ endCong (domCodCong UnitF MX.toTwo) ⟩
    End (DomCod UnitF (ΣP (Bool , isSetBool) MX.Two))
      Iso⟨ Split.split (Bool , isSetBool) MX.Two ⟩
    (Σ Bool λ b → End (DomCod UnitF (MX.Two b)))
      Iso⟨ dropFalse MX.vanish ⟩
    End (DomCod UnitF (ΣP PX₀ (λ _ → MX.UnitP)))
      Iso⟨ Split.split PX₀ (λ _ → MX.UnitP) ⟩
    (Σ ⟨ PX₀ ⟩ λ _ → End (DomCod UnitF MX.UnitP))
      Iso⟨ MX.dropContr (λ _ → MX.isContrUnitEnd) ⟩
    ⟨ PX₀ ⟩ ∎Iso
    where module MX = MiddleX

  key : (K : Functor 𝔻 (SET ℓ-zero))
      → Iso (Nat ⟦ Γ ⟧m (appFX K))
            (Σ ⟨ P₀ ⟩ λ p → (s : ⟨ S' p ⟩) → Nat ⟦ Γ ⊗ Cont.M (R p) s ⟧m K)
  key K =
    Nat ⟦ Γ ⟧m (appFX K)
      Iso⟨ unitIso (appFX K) ⟩
    Nat (⟦ Γ ⟧m ×F UnitF) (appFX K)
      Iso⟨ CoyShift.coyShift UnitF (appFX K) ⟩
    End (DomCod UnitF (CodL (appFX K)))
      Iso⟨ endCong (domCodCong UnitF M.toTwo) ⟩
    End (DomCod UnitF (ΣP (Bool , isSetBool) M.Two))
      Iso⟨ Split.split (Bool , isSetBool) M.Two ⟩
    (Σ Bool λ b → End (DomCod UnitF (M.Two b)))
      Iso⟨ dropFalse M.vanish ⟩
    End (DomCod UnitF (ΣP P₀ M.Cod3))
      Iso⟨ Split.split P₀ M.Cod3 ⟩
    (Σ ⟨ P₀ ⟩ λ p → End (DomCod UnitF (M.Cod3 p)))
      Iso⟨ Σ-cong-iso-snd (λ p → compIso (endCong (M.toFr p)) (endΠ ⟨ S' p ⟩ (M.Fr p))) ⟩
    (Σ ⟨ P₀ ⟩ λ p → (s : ⟨ S' p ⟩) → End (M.Fr p s))
      Iso⟨ Σ-cong-iso-snd (λ p → codomainIsoDep λ s →
             compIso (M.perPS p s) (⊗Iso (Cont.M (R p) s) K)) ⟩
    (Σ ⟨ P₀ ⟩ λ p → (s : ⟨ S' p ⟩) → Nat ⟦ Γ ⊗ Cont.M (R p) s ⟧m K) ∎Iso
    where module M = MiddleF K

------------------------------------------------------------------------
-- For an arbitrary monomial

xLemma : (Γ : Mon) → Iso (Nat ⟦ Γ ⟧m SndF) ⟨ Mon.PX Γ ⟩
xLemma (mon P₀ R PX₀) = Setup.xLem P₀ R PX₀

keyLemma : (Γ : Mon) (K : Functor 𝔻 (SET ℓ-zero))
  → Iso (Nat ⟦ Γ ⟧m (appFX K))
        (Σ ⟨ Mon.P Γ ⟩ λ p → (s : ⟨ Cont.S (Mon.R Γ p) ⟩)
           → Nat ⟦ Γ ⊗ Cont.M (Mon.R Γ p) s ⟧m K)
keyLemma (mon P₀ R PX₀) = Setup.key P₀ R PX₀
