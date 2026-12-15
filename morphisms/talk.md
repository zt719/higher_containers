# Whiteboard talk: morphisms of higher containers (40 min)

## 1. Containers (≈ 8 min)

- A container is `S ◃ P`, with `⟦S ◃ P⟧ X = Σ (s : S). P s → X`.
- Examples: List, Maybe.
- Containers have initial and terminal algebras (W- and M-types).
- **Tools** (keep on the board). Write `A →_C B` for morphisms in a
  category C; in Set just `A → B`. Natural transformations are ends:
  `G →_{Set→Set} F = ∫_X G X → F X`. For `K : C → Set`:

  ```
  Yoneda:    ∫_X (A →_C X) → K X  ≅  K A
  Coyoneda:  K A  ≅  ∫^X K X × (X →_C A)
  ```

- **Morphisms are small** (two lines of Yoneda; this previews the method):

  ```
  ∫_X ⟦S ◃ P⟧ X → ⟦T ◃ Q⟧ X
    ≅ Π s. ∫_X (P s → X) → ⟦T ◃ Q⟧ X
    ≅ Π s. Σ t. Q t → P s
  ```

- **Question:** what happens at higher kinds, e.g. `(* → *) → *`?

## 2. Example: H F = F (F 1) (≈ 8 min)

- `id` is one morphism.
- A second morphism:

  ```
  α_F x = F (λ _ → F! x) x        where F! : F (F 1) → F 1
  ```

  Every inner element is replaced by the shape of the outer one.
- It is not the identity; take F = List:

  ```
  [[a,b],[c]]  ↦  [[*,*],[*,*]]
  ```

- So `∫_F F (F 1) → F (F 1)` has at least 2 elements. Are there more?

## 3. Yoneda yoga: ∫_F F (F 1) → F (F 1) (≈ 17 min)

Write `H F = F (F 1)`.

1. **Coyoneda** (C = Set, K = F, at F 1), then move the coend out:

   ```
   ∫_F H F → H F
     ≅ ∫_F (∫^A F A × (A → F 1)) → H F       (Coyoneda)
     ≅ ∫_A ∫_F F A × (A → F 1) → H F         (map out of coend, Fubini)
   ```

2. **Goal:** to apply Yoneda in `Set → Set`, we want the domain to be
   representable: `F A × (A → F 1) ≅ G_A →_{Set→Set} F` for some `G_A`.
   Derive it:

   ```
   F A × (A → F 1)
     ≅ (∫_X (A → X) → F X) × (A → ∫_X (1 → X) → F X)   (Yoneda, twice)
     ≅ (∫_X (A → X) → F X) × (∫_X A → X → F X)         (∫ commutes with A → _ ; 1 → X ≅ X)
     ≅ (∫_X (A → X) → F X) × (∫_X A × X → F X)         (currying)
     ≅ ∫_X ((A → X) → F X) × (A × X → F X)             (∫ commutes with ×)
     ≅ ∫_X (A → X) + A × X → F X                       (map out of +)
     = G_A →_{Set→Set} F
   ```

   So `G_A X = (A → X) + A × X`: each factor contributes one summand.
   Box it now.

3. **Yoneda in `Set → Set`:**

   ```
   ∫_A ∫_F F A × (A → F 1) → H F
     ≅ ∫_A ∫_F (G_A →_{Set→Set} F) → H F
     ≅ ∫_A H G_A                               (Yoneda, C = Set → Set)
   ```

4. **Compute:**

   ```
   H G_A = G_A (G_A 1) = (A → 1 + A) + A × (1 + A)

   ∫_A H G_A
     ≅ ∫_A (A → 1 + A)  +  ∫_A A × (1 + A)    (in Set, ∫ commutes with +)
     ≅ 2 + 0                                  (Yoneda; covariant end = value at 0)
     ≅ 2
   ```

   The two elements are exactly `id` and `α` from §2.

## 4. Outlook (≈ 5 min, optional)

- Higher containers as long βη normal forms built from Π and Σ.
- The same steps (Coyoneda, the `G_A` trick, Yoneda) give a small
  representation of morphisms of higher containers of any kind:
  shapes forwards, occurrences of each variable backwards, and recursively
  a morphism between the arguments, whose source is glued with the whole
  source monomial (the context).
- The key step is a key lemma: a target occurrence of `x` must come from a
  source occurrence of the same `x`.
- The Agda formalisation of the end calculus is under way.

## Tips

- If time is short: keep §3, cut §4 or shorten §1.
- Say early that "small" means a set given by syntax; the punchline is
  that the higher-kind answer is small too, and here it is computably 2.
