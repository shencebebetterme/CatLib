/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:33:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProfiniteAction
public import CatLib.FusionCategory.Frobenius.PrimeToQuotient
public import CatLib.FusionCategory.Frobenius.PowerLifting

/-! # Finite quotients with prescribed exponent and Kummer characters

For a finite quotient of order m we test all maps to that quotient and
all characters of order dividing m. Topological finite generation makes
this a finite test. The resulting cover is preserved by every continuous
endomorphism and its exponent still divides m.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {P A D : Type} [Group P] [TopologicalSpace P]
  [Group A] [Group D] {p m : ℕ}

def test (P : Type) [Group P] [TopologicalSpace P] (D : Type) [Group D]
    [TopologicalSpace D] : Subgroup P :=
  ⨅ f : P →ₜ* D, f.toMonoidHom.ker

theorem test_mem [TopologicalSpace D] {x : P} :
    x ∈ test P D ↔ ∀ f : P →ₜ* D, f x = 1 := Subgroup.mem_iInf

instance [TopologicalSpace D] : (test P D).Normal :=
  ⟨fun a h b => test_mem.mpr fun f => by
    rw [map_mul,map_mul,(test_mem.mp h) f,mul_one,map_inv,mul_inv_cancel]⟩

theorem test_open [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    [Group.FG A] (j : A →* P) (d : DenseRange j) : IsOpen (test P D : Set P) := by
  have := finite_continuous_hom j d D
  rw [test,Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun f => (isOpen_discrete ({1} : Set D)).preimage f.continuous

theorem test_stable [TopologicalSpace D] (a : P →* P) (c : Continuous a) {x : P}
    (h : x ∈ test P D) : a x ∈ test P D :=
  test_mem.mpr fun f => test_mem.mp h (f.comp ⟨a,c⟩)

structure Refined (N C : OpenNormalSubgroup P) (m : ℕ) (D : Type) [Group D] : Prop where
  le : C ≤ N
  pow : ∀ x : P, x ^ m ∈ C
  stable : ∀ a : P →* P, Continuous a → ∀ x ∈ C, a x ∈ C
  chars : ∀ f : P →* D, IsOpen (f.ker : Set P) → C.toSubgroup ≤ f.ker

variable [IsTopologicalGroup P] [CompactSpace P] in
theorem refine_exponent [Group.FG A] (j : A →* P) (d : DenseRange j)
    (N : OpenNormalSubgroup P) (order : ∀ x : D, x ^ Nat.card (P ⧸ N.toSubgroup) = 1)
    [Finite D] : ∃ C, Refined N C (Nat.card (P ⧸ N.toSubgroup)) D := by
  let Q := P ⧸ N.toSubgroup
  have : DiscreteTopology Q := QuotientGroup.discreteTopology N.isOpen
  let _ : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  let C : OpenNormalSubgroup P := ⟨⟨test P Q ⊓ test P D,
    (test_open j d).inter (test_open j d)⟩,inferInstance⟩
  refine ⟨C,fun x h => ?_,fun x => ?_,fun a c x h => ?_,fun f o x h => ?_⟩
  · exact (QuotientGroup.eq_one_iff (N := N.toSubgroup) x).mp
      (test_mem.mp h.1 ⟨QuotientGroup.mk' _,QuotientGroup.continuous_mk⟩)
  · exact ⟨test_mem.mpr fun f => (map_pow f x _).trans pow_card_eq_one',
      test_mem.mpr fun f => (map_pow f x _).trans (order _)⟩
  · exact ⟨test_stable a c h.1,test_stable a c h.2⟩
  exact test_mem.mp h.2 ⟨f,Images.continuous_discrete o⟩

variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
  [T2Space P] {π : B →* P} {S : Set B}

theorem Refined.restrict {N C : OpenNormalSubgroup P} (r : Refined N C m D)
    (c : Continuous π) (s : Surjective π) (h : TameKernel p π S) (hp : p.Prime)
    (d : ¬ p ∣ Nat.card D) (f : B →* D) (o : IsOpen (f.ker : Set B))
    (a : ∀ x ∈ S, f x = 1) : C.toSubgroup.comap π ≤ f.ker := by
  have le : π.ker ≤ f.ker := by
    apply h.generate.trans
    apply closure_minimal _ (f.ker.isClosed_of_isOpen o)
    apply Subgroup.normalClosure_le_normal
    rintro x (t|⟨_,t⟩)
    · exact a _ t
    exact Primary.trivial hp f o d t
  let q := π.liftOfSurjective s ⟨f,le⟩
  have eq (g) : q (π g) = f g := by simp [q]
  have op : IsOpen (q.ker : Set P) := by
    rw [← (c.isClosedMap.isQuotientMap c s).isOpen_preimage]
    have e : π ⁻¹' (q.ker : Set P) = (f.ker : Set B) :=
      Set.ext (fun g => show q (π g) = 1 ↔ f g = 1 by rw [eq])
    rwa [e]
  intro x hx
  exact (eq x).symm.trans (r.chars q op hx)

omit [IsTopologicalGroup B] in
theorem induced (c : Continuous π) (s : Surjective π) (h : TameKernel p π S)
    (away : Away p P) (a : B →* B) (ca : Continuous a) (st : ∀ x ∈ S, a x ∈ S) :
    ∃ b : P →* P, Continuous b ∧ ∀ x, b (π x) = π (a x) := by
  have le : π.ker ≤ (π.comp a).ker := by
    apply h.generate.trans
    apply closure_minimal _ (show IsClosed ((π.comp a).ker : Set B) from isClosed_eq (c.comp ca) continuous_const)
    apply Subgroup.normalClosure_le_normal
    rintro x (t|⟨_,t⟩)
    · exact h.kill _ (st x t)
    exact away _ (t.map (π.comp a) (c.comp ca))
  let q := π.liftOfSurjective s ⟨π.comp a,le⟩
  have eq (x) : q (π x) = π (a x) := by simp [q]
  refine ⟨q,(c.isClosedMap.isQuotientMap c s).continuous_iff.mpr ?_,eq⟩
  rw [show q ∘ π = π ∘ a from funext eq]
  exact c.comp ca

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
