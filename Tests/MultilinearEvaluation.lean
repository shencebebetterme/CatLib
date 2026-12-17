/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:24:20 +08:00
-/
import CatLib.FusionCategory.Rigidity.MultilinearRepresentation

/-! # Universal property of iterated cochain evaluation -/

open CategoryTheory MonoidalCategory CatLib CatLib.DavydovYetter
open CatLib.DavydovYetter.Multilinear

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    [Preadditive D] [Linear k D] [F.Additive] [F.Linear k]
    [∀ X Y : D, Module.Finite k (X ⟶ Y)] (B : RelativeCenter F) [HasRightDual B]
    (n : ℕ) (P R : D) [HasRightDual R]

example (t : Family F n P R B.1) (h : Natural t) :
    ∃! g : P ⟶ R ⊗ (Cobar.term (step k F) B n).1, expand k F B g = t := by
  obtain ⟨g, hg⟩ := exists_expand k F B h
  exact ⟨g, hg, fun _ hf => expand_injective k F B (hf.trans hg.symm)⟩

#print axioms CatLib.DavydovYetter.Multilinear.expand_change
#print axioms CatLib.DavydovYetter.Multilinear.expand_prepend
#print axioms CatLib.DavydovYetter.Multilinear.expandEquiv
