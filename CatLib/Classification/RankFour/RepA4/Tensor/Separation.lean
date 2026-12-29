/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:39:00 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Tensor.Cover
public import CatLib.Classification.RankFour.RepA4.Tensor.Invariant
import CatLib.TensorCategory.Pivotal.SelfPairingSum
import CatLib.TwoCategory.Pointed.Rep.SelfPairing

/-! # Separation by the self-pairing of the orbit sum

Forgetting equivariance leaves the sum of the three different nonunit
lines. Each contributes its associator sign. Thus the tensor invariant
of the two categories takes the values 3 and −3.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory CategoricalGroupAction TensorCategory LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

namespace Triality
open EquivariantObject Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
variable (i : ZMod 2)

private theorem trace_sum (p : ExactPairing (triplet i).obj (triplet i).obj) :
    pairingTrace ℂ p p = 3 * (root i : ℂ) := by
  let x (g : Three) := line i (rotate g Klein.x)
  have sep (g h : Three) (t : Nonempty (x g ≅ x h)) : g = h :=
    (show ∀ s t : Three, rotate s Klein.x = rotate t Klein.x → s = t by
      decide +kernel) g h ((lines i).eq_of_iso t.some)
  let j : (triplet i).obj ≅ ⨁ x :=
    biproduct.mapIso (f := orbit Three (line i Klein.x)) (fun g => (act_line i g Klein.x).some)
  obtain ⟨q,d⟩ := SelfPairing.transport j p
  have eq : pairingTrace ℂ p p = pairingTrace ℂ q q :=
    (pairingTrace_eq_iff ℂ p p _).mpr (d.symm.trans (pairingTrace_asHom ℂ q q))
  have each (g : Three) : ∃ r : ExactPairing (x g) (x g), pairingTrace ℂ r r = root i := by
    let b := rotate g Klein.x
    have ne : b ≠ 1 := mt (rotate g).map_eq_one_iff.mp (by decide +kernel)
    obtain ⟨r,hr⟩ := TwoCategory.Pointed.line_self_pairing (law i) (normalized i) b
      ((sq b).symm.trans (Klein.square b))
    rw [restriction i b ne] at hr
    exact ⟨r,(pairingTrace_eq_iff ℂ _ _ _).mpr hr⟩
  choose r hr using each
  rw [eq,SelfPairing.trace_biproduct ℂ x sep r q]
  simp [hr]

theorem loop_value : loop (table i) = 3 * (root i : ℂ) := by
  let F := EquivariantObject.forget Three (Plane i)
  let e : (labels i 1).rep ≅ triplet i :=
    eqToIso (congrArg SimpleClass.rep (labels_one i)) ≪≫ SimpleClass.repOfIso _
  obtain ⟨p,hp⟩ := SelfPairing.transport_trace ℂ F (pairing (table i)) (F.mapIso e)
  exact hp.trans (trace_sum i p)

theorem loop_injective : Function.Injective (fun j : ZMod 2 => loop (table j)) := by
  intro r s h
  have t := (loop_value r).symm.trans (h.trans (loop_value s))
  exact root_injective (Units.ext (mul_left_cancel₀ (by norm_num : (3:ℂ) ≠ 0) t))

theorem tensor_iff (j : ZMod 2) : IsTensorEquivalent ℂ (Model i) (Model j) ↔ i = j := by
  constructor
  · intro h
    exact loop_injective (loop_eq (table i) (table j) h)
  · rintro rfl
    exact ⟨𝟭 _,inferInstance,IsFaithfulExactLinear.of_isEquivalence _,inferInstance⟩

end Triality

variable {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = RankFour.Model.repA4.table)
    {f : Fin 4 ≃ SimpleClass D} (s : categoryTable ℂ f = RankFour.Model.repA4.table)

include h in
theorem tensor_normal_form :
    ∃! i : ZMod 2, IsTensorEquivalent ℂ C (Triality.Model i) := by
  obtain ⟨i,t⟩ := Triality.cover h
  exact ⟨i,t,fun j u => (Triality.tensor_iff j i).mp (u.symm.trans t)⟩

theorem tensor_iff : IsTensorEquivalent ℂ C D ↔ loop h = loop s := by
  refine ⟨loop_eq h s,fun z => ?_⟩
  obtain ⟨i,t⟩ := Triality.cover h
  obtain ⟨j,u⟩ := Triality.cover s
  have eq : i = j := Triality.loop_injective
    ((loop_eq h (Triality.table i) t).symm.trans (z.trans (loop_eq s (Triality.table j) u)))
  subst j
  exact t.trans u.symm

end CatLib.RankFour.RepA4
