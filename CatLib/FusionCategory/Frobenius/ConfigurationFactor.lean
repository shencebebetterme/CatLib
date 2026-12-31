/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:34:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeometricDetectors
public import CatLib.FusionCategory.Frobenius.AffineSubgroups

/-! # Factoring finite geometric quotients through the curve power relations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension

variable {J l Q : Type} [Field l] [Finite l] {P : NormalExtension (MvPolynomial J l)}
    {C : Constants P l} {D : MvPolynomial J l} {H : Subgroup P.G} {m : ℕ} [Group Q]
    {π : C.degree.ker →* Q}

theorem Bounded.factor (h : Bounded D H m π) :
    ∃ f : (OpenChart.full C D).quotient H m →* Q,
      IsOpen (f.ker : Set ((OpenChart.full C D).quotient H m)) ∧ Surjective f ∧
      ∀ a, f ((OpenChart.full C D).s H m (geometric (OpenChart.full C D) a)) = π a := by
  let X := OpenChart.full C D
  have cl : IsClosed (C.degree.ker : Set P.G) := isClosed_eq C.continuous_degree continuous_const
  have : CompactSpace C.degree.ker := isCompact_iff_compactSpace.mp cl.isCompact
  have closed := π.ker.isClosed_of_isOpen h.op
  have le : P.relations D ≤ π.ker.map C.degree.ker.subtype := by
    apply relations_le (closed.isCompact.image continuous_subtype_val).isClosed
    intro g hg
    let a : C.degree.ker := ⟨_,C.unramified D g hg⟩
    exact ⟨a,h.unram a hg,rfl⟩
  have k : (geometric X).ker ≤ π.ker := by
    intro g mg
    have one : P.project D g.val = 1 :=
      congrArg (X.i : X.B → X.A) (show geometric X g = 1 from mg) |>.trans (map_one _)
    obtain ⟨a,v,e⟩ := le ((QuotientGroup.eq_one_iff _).mp one)
    exact (show a = g from Subtype.ext e) ▸ v
  let q := (geometric X).liftOfSurjective (surj X) ⟨π,k⟩
  have eq (g) : q (geometric X g) = π g := by simp [q]
  have u : Continuous (geometric X) := (X.cont.comp continuous_subtype_val).subtype_mk _
  have op : IsOpen (q.ker : Set X.B) := by
    rw [← (u.isClosedMap.isQuotientMap u (surj X)).isOpen_preimage]
    have e : geometric X ⁻¹' (q.ker : Set X.B) = (π.ker : Set C.degree.ker) :=
      Set.ext (fun g => show q (geometric X g) = 1 ↔ π g = 1 by rw [eq])
    rw [e]
    exact h.op
  have sub : X.relations H m ≤ q.ker := by
    apply Subgroup.topologicalClosure_minimal _ _ (q.ker.isClosed_of_isOpen op)
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x,⟨g,c,t,e⟩,rfl⟩
    let a : C.degree.ker := ⟨_,C.valuation_inertia g (curve_valuation c)⟩
    have r : geometric X a = x := Subtype.ext e
    change q (x^m) = 1
    rw [map_pow,← r,eq]
    exact h.curves a c t
  let f : X.quotient H m →* Q := QuotientGroup.lift _ q sub
  refine ⟨f,?_,fun a => ?_,eq⟩
  · have c := X.continuous_s H m
    rw [← (c.isClosedMap.isQuotientMap c (X.onto_s H m)).isOpen_preimage]
    exact op
  obtain ⟨a,rfl⟩ := h.onto a
  exact ⟨X.s H m (geometric X a),eq a⟩

end Detectors

end CatLib.Frobenius.External.Companion.Specialization
