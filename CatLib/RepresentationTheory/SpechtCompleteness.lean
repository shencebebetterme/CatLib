/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:28:49 +08:00
-/
module

public import CatLib.RepresentationTheory.SpechtClassification

/-! # Completeness of Young projectors

Decomposing the regular module yields a resolution of one by two-sided
multiples of the Young projectors. Each nonzero element is detected by
a single Specht module and can be compressed to its projector.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open CategoryTheory Equiv FiniteGroupRepresentations
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}
local notation "G" => Perm (Fin n)
local notation "A" => k[G]

theorem simple_ideal (S : Ideal (A)) [IsSimpleModule (A) S] :
    ∃ p : Nat.Partition n, Nonempty (S ≃ₗ[A] space k p) := by
  have : Module.Finite k S := inferInstanceAs (Module.Finite k (S.restrictScalars k))
  let X := ofModule k (G) S
  have : Simple (ModuleCat.of (A) S) := simple_iff_isSimpleModule.mpr inferInstance
  have : Simple ((modules k (G)).obj X) := Simple.of_iso (ofModuleIso k (G) S)
  have : Simple X := (modules k (G)).simple_of_simple_obj _
  obtain ⟨p,⟨e⟩⟩ := exists_shape k X
  let f := (ofModuleIso k (G) S).symm ≪≫ (modules k (G)).mapIso e.symm ≪≫ moduleIso k p
  exact ⟨p,⟨f.toLinearEquiv⟩⟩

variable (n) in
theorem regular_decomposition :
    ∃ (m : ℕ) (p : Fin m → Nat.Partition n), Nonempty ((A) ≃ₗ[A] (∀ i, space k (p i))) := by
  let : NeZero (Nat.card (G) : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨m,S,e,h⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp (A) (A)
  let f := e.trans (DirectSum.linearEquivFunOnFintype (A) _ _)
  choose p hp using fun i => simple_ideal k (S i)
  exact ⟨m,p,⟨f.trans (LinearEquiv.piCongrRight fun i => (hp i).some)⟩⟩

theorem projector_span (a : A) :
    ∃ (m : ℕ) (p : Fin m → Nat.Partition n) (b c : Fin m → A),
      ∑ i, b i * projector k (p i) * c i = a := by
  obtain ⟨m,p,⟨e⟩⟩ := regular_decomposition k n
  choose b hb using fun i => Ideal.mem_span_singleton'.mp (e a i).property
  let f (i : Fin m) := e.symm.toLinearMap.comp (LinearMap.single (A) (fun j => space k (p j)) i)
  refine ⟨m,p,b,fun i => f i (generator k (p i)),?_⟩
  have h (i : Fin m) : b i * projector k (p i) * f i (generator k (p i)) =
      e.symm (Pi.single i (e a i)) := by
    change (b i * projector k (p i)) • f i (generator k (p i)) = _
    rw [← map_smul, mul_smul, generator_fixed]
    have eq : b i • generator k (p i) = e a i := Subtype.ext (hb i)
    rw [eq]
    rfl
  simp only [h, ← map_sum, Finset.univ_sum_single, LinearEquiv.symm_apply_apply]

theorem detects {a : A} (ha : a ≠ 0) :
    ∃ (p : Nat.Partition n) (x : space k p), a • x ≠ 0 := by
  obtain ⟨m,p,⟨e⟩⟩ := regular_decomposition k n
  by_contra! h
  apply ha
  apply e.injective
  rw [map_zero]
  have eq : e a = a • e 1 := by rw [← map_smul,smul_eq_mul,mul_one]
  rw [eq]
  exact funext fun i => h (p i) (e 1 i)

/-- Every nonzero element generates at least one Young projector as a
two-sided multiple. -/
theorem compress {a : A} (ha : a ≠ 0) :
    ∃ (p : Nat.Partition n) (b c : A),
      projector k p * b * a * c * projector k p = projector k p := by
  obtain ⟨p,x,hx⟩ := detects k ha
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp x.property
  obtain ⟨b,hb⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp
    (simple_space k p)).2 _ hx (generator k p)
  have eq : b * (a * x.val) = projector k p := congrArg Subtype.val hb
  exact ⟨p,b,c,by rw [mul_assoc,mul_assoc,mul_assoc,hc,eq,projector_idem]⟩

theorem complete {a : A} (ha : a ≠ 0) :
    ∃ (p : Nat.Partition n) (b c : A), projector k p * b * a * c * projector k p ≠ 0 := by
  obtain ⟨p,b,c,h⟩ := compress k ha
  exact ⟨p,b,c,by rw [h]; exact projector_ne_zero k p⟩

end CatLib.Specht
