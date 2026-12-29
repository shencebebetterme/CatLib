/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:49:25 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.FixedLine
public import CatLib.FusionCategory.FusionMultiplicity.SlotBasis
public import CatLib.TensorCategory.Equivariantization.HomAction

/-! # Characters on fixed tensor channels

For three fixed simple lines, the group acts on the fusion space by an
inverse permutation of trivalent basis vectors, multiplied by the two
input characters and the inverse output character. Thus the dimension
of the space of equivariant vertices is a weighted count of fixed slots.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory MonoidalCategory CategoricalGroupAction EquivariantObject FusionChannels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I J k : Type z} {M : Type} [DecidableEq I] [DecidableEq J] [DecidableEq M]
  [Field k] [Fintype I] [Fintype J] [Fintype M] {N : Rules I M} {P : Rules J M}

namespace Relabel
variable (e : N.Relabel P)
local notation "R" => CategoryTheory.Equivalence.functor (GradedVec.reindex (k := k) (Relabel.equiv e))

omit [Fintype I] [Fintype J] [Fintype M] in
theorem lineIso_one (a : I) :
    component (e.lineIso (k := k) a (e.equiv a) rfl).hom a (lineOne a) =
      lineOne (e.equiv a) := rfl

theorem map_slotVertex {a b c : I} {x y z : J}
    (ha : e.equiv a = x) (hb : e.equiv b = y) (hc : e.equiv c = z) (i : M) :
    (e.lineIso c z hc).hom ≫ (R).map (P.slotVertex k x y z (e.slots a b c i)) =
      N.slotVertex k a b c i ≫
        N.tensorHom (e.lineIso a x ha).hom (e.lineIso b y hb).hom ≫
          (e.tensorIso _ _).hom := by
  subst x y z
  apply from_line_ext
  simp only [component_comp,slotVertex_generator,tensorHom_pure,tensorIso_pure,
    component_map,lineIso_one]

theorem pull_slotVertex {a b c : I} {x y z : J}
    (ha : e.equiv a = x) (hb : e.equiv b = y) (hc : e.equiv c = z) (i : M) :
    (e.lineIso c z hc).hom ≫ (R).map (P.slotVertex k x y z (e.slots a b c i)) ≫
      (e.tensorIso _ _).inv ≫
        N.tensorHom (e.lineIso a x ha).inv (e.lineIso b y hb).inv =
      N.slotVertex k a b c i := by
  rw [← Category.assoc,e.map_slotVertex ha hb hc,Category.assoc,Category.assoc,
    Iso.hom_inv_id_assoc,tensorHom_comp,Iso.hom_inv_id,Iso.hom_inv_id,tensorHom_id,
    Category.comp_id]

end Relabel


namespace Symmetry
variable {G : Type*} [Group G] {A : N.Recoupling k} (s : Symmetry A G)
  {a b c : I} (ha : ∀ g, (s.relabel g).equiv a = a) (hb : ∀ g, (s.relabel g).equiv b = b)
  (hc : ∀ g, (s.relabel g).equiv c = c) (α β γ : G →* k)


theorem translate_slot (g : G) (i : M) :
    letI := s.action
    letI := s.tensorAction
    translate g (s.fixedLine hc γ) (s.fixedLine ha α ⊗ s.fixedLine hb β)
      (N.slotVertex k a b c ((s.relabel g).slots a b c i)) =
    (γ g⁻¹ * α g * β g) • N.slotVertex k a b c i := by
  let e := s.relabel g
  change (γ g⁻¹ • (e.lineIso (k := k) _ _ (hc g)).hom) ≫
    (GradedVec.reindex e.equiv).functor.map
      (N.slotVertex k a b c (e.slots a b c i)) ≫
    (e.tensorIso _ _).inv ≫ N.tensorHom
      (α g • (e.lineIso (k := k) _ _ (ha g)).inv)
      (β g • (e.lineIso (k := k) _ _ (hb g)).inv) = _
  rw [tensorHom_whisker,tensorHom_smul_id,tensorHom_id_smul]
  simp only [Linear.comp_smul,Linear.smul_comp,smul_smul,mul_assoc]
  rw [← N.tensorHom_whisker,e.pull_slotVertex (ha g) (hb g) (hc g)]
  congr 1
  ac_rfl

theorem trace_on_permuted_basis {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module k V] (B : Module.Basis ι k V) (e : Equiv.Perm ι)
    (f : V →ₗ[k] V) (r : k) (hf : ∀ i : ι, f (B (e i)) = r • B i) :
    LinearMap.trace k V f = (Fintype.card {i // e i = i} : k) * r := by
  rw [LinearMap.trace_eq_matrix_trace k B,Matrix.trace,← e.sum_comp]
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,hf,map_smul,Module.Basis.repr_self,
    Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Fintype.card_subtype]
  · simp [eq_comm]
  · intro i _; exact Finset.mem_univ _

include ha hb hc in
theorem slot_fixed_iff (g : G) (i : M) :
    N.allows a b c i ↔ N.allows a b c ((s.relabel g).slots a b c i) := by
  have q := (s.relabel g).allows a b c i
  rw [ha g,hb g,hc g] at q
  rw [q]

def perm (g : G) : Equiv.Perm (N.Slot a b c) :=
  Equiv.subtypeEquiv ((s.relabel g).slots a b c) (s.slot_fixed_iff ha hb hc g)

def count (g : G) : ℕ := Fintype.card {i // s.perm ha hb hc g i = i}

theorem channel_character (g : G) :
    letI := s.action
    letI := s.tensorAction
    (homAction k (s.fixedLine hc γ) (s.fixedLine ha α ⊗ s.fixedLine hb β)).character g =
      (s.count ha hb hc g : k) * (γ g⁻¹ * α g * β g) := by
  let := s.action
  let := s.tensorAction
  apply trace_on_permuted_basis (N.slotBasis k a b c) (s.perm ha hb hc g)
  intro i
  rw [slotBasis_apply,slotBasis_apply]
  exact s.translate_slot ha hb hc α β γ g i.val

theorem slot_multiplicity [Fintype G] [Invertible (Nat.card G : k)] :
    letI := s.action
    letI := s.tensorAction
    (Module.finrank k (s.fixedLine hc γ ⟶ s.fixedLine ha α ⊗ s.fixedLine hb β) : k) =
      (Nat.card G : k)⁻¹ *
        ∑ g, (s.count ha hb hc g : k) * (γ g⁻¹ * α g * β g) := by
  let := s.action
  let := s.tensorAction
  rw [finrank_eq_average]
  simp_rw [s.channel_character ha hb hc α β γ]

end Symmetry
end CatLib.FusionMultiplicity.Rules
