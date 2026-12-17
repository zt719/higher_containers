{-# OPTIONS --cubical #-}

-- Agda companion to morphisms.tex.  Everything here is proved; there are
-- no postulates.
--
--   Ends        explicit ends and coends, profunctors           (§2.1)
--   Facts       Lemma 4 (i), (iii), (iv), (v)                    (§2.2)
--   Sums        Lemma 4 (vi) and Lemma 5 (connected functors)    (§2.2, 2.4)
--   Yoneda      Yoneda, Coyoneda; map out of Σ                   (§2.3)
--   Shift       the shift lemma                                  (§2.5)
--   Fresh       the fresh element lemma                          (§2.5)
--   Categories  I → Set (with δ i) and Set → Set (with G + F)
--   Param       ends depending on a parameter, Fubini,
--               natural isos lift under an end
--   FirstOrder  first-order containers, representation theorem   (§1.1)
--   Cont2       second-order containers as functors on Set → Set (§4.1)
--   Theorem2    representation theorem for kind (*→*)→*, from the
--               key lemma (§4.3)
--   KeyLemma    the key lemma (§4.2), and the theorem without
--               hypotheses: representation₂
--   Kinds       kinds, contexts, their categories; 0, 1, coproducts (§6.1)
--   HCont       higher containers in a context and their extensions (§6.2)

module All where

import Ends
import Facts
import Sums
import Yoneda
import Shift
import Fresh
import Categories
import Param
import FirstOrder
import Cont2
import Theorem2
import KeyLemma
import Kinds
import HCont
import Cont2FX
import KeyLemmaFX
import TheoremFX
