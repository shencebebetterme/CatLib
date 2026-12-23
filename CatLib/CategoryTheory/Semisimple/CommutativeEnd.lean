/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:22:57 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.EndRing
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Multiplicity-free objects and commutation of endomorphisms -/

@[expose] public section
namespace CatLib
open CategoryTheory Limits Category Module
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] {X : C}

theorem IsFiniteSemisimple.simple_retraction (ss : IsFiniteSemisimple X)
    {S : C} [Simple S] {i : S ⟶ X} (n : i ≠ 0) : ∃ p : X ⟶ S, i ≫ p = 𝟙 S := by
  obtain ⟨r,V,s,⟨e⟩⟩ := ss
  obtain ⟨j,h⟩ : ∃ j, i ≫ e.hom ≫ biproduct.π V j ≠ 0 := by
    by_contra! h
    apply n
    apply (cancel_mono e.hom).mp
    apply biproduct.hom_ext
    intro j
    rw [assoc,h,zero_comp,zero_comp]
  let := s j
  let := (isIso_iff_nonzero _).mpr h
  exact ⟨_,(show i ≫ (e.hom ≫ biproduct.π V j) ≫ inv (i ≫ e.hom ≫ biproduct.π V j) = 𝟙 S by
    rw [← assoc,IsIso.hom_inv_id])⟩

/-- In a split category commutativity of the endomorphism ring detects
multiplicity one on the simple summands. -/
theorem IsFiniteSemisimple.commutative_iff (k : Type*) [Field k] [IsAlgClosed k]
    [Linear k C] [LocallyFinite k C] (ss : IsFiniteSemisimple X) :
    IsMulCommutative (End X) ↔ ∀ i : SimpleClass C, Module.finrank k (i.rep ⟶ X) ≤ 1 := by
  constructor
  · intro h i
    apply finrank_le_one_iff.mpr
    by_cases e : ∃ f : i.rep ⟶ X, f ≠ 0
    · obtain ⟨f,n⟩ := e
      obtain ⟨p,t⟩ := ss.simple_retraction n
      refine ⟨f,fun g => ?_⟩
      obtain ⟨r,w⟩ := endomorphism_simple_eq_smul_id k (g ≫ p)
      have eq : (p ≫ g) ≫ p ≫ f = (p ≫ f) ≫ p ≫ g :=
        congrArg End.asHom (IsMulCommutative.is_comm.comm (End.of (p ≫ f)) (End.of (p ≫ g)))
      have v : (g ≫ p) ≫ f = g := by
        have b := congrArg (fun a => f ≫ a) eq
        simpa only [← assoc,t,id_comp] using b
      exact ⟨r,by rw [← w,Linear.smul_comp,id_comp] at v; exact v⟩
    · push Not at e
      exact ⟨0,fun g => ⟨0,by simp [e g]⟩⟩
  · intro h
    refine ⟨⟨fun f g => End.ext ?_⟩⟩
    apply Semisimple.map_ext_simple (𝟭 C) ss
    intro i s
    change s ≫ g.asHom ≫ f.asHom = s ≫ f.asHom ≫ g.asHom
    by_cases ns : s = 0
    · simp [ns]
    have one := (h i).antisymm (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨s,ns⟩)
    have line := (finrank_eq_one_iff_of_nonzero' s ns).mp one
    obtain ⟨a,ea⟩ := line (s ≫ g.asHom)
    obtain ⟨b,eb⟩ := line (s ≫ f.asHom)
    rw [← assoc,← assoc s f.asHom,← ea,← eb,Linear.smul_comp,Linear.smul_comp,← ea,← eb,smul_comm]

end CatLib
