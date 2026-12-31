/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:17:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.JointConfiguration

/-! # An ordered regular covering over the common open -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open ColoredBraid Sphere
variable {m : ℕ} {B G : Type} [CommRing B] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {O S' : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {J : Subgroup (RingAut S')}
    {P : Realized m e v ρ O S'} (A : Labels P H J)
variable {ι : Type*} {D : Type} [Group D] {w : Fin n → ι} [IsDomain R]
    {p : ℕ} {lab : Labels P (colorPerm w) J} {pos : 0 < m}
    {f : stabilizer w →* D}

namespace Refinement

variable (M : Refinement p lab pos f)

def base : C(M.Z,Space n) :=
  let _ := scalarTower P.params P.layer.le
  P.project.comp M.proj

theorem projects (z : M.Z) : forget _ (M.base z) = M.r z :=
  let _ := scalarTower P.params P.layer.le
  let _ := lab.scalar.action
  congrFun M.joint.over z

theorem equivariant (g : M.U) (z : M.Z) (s : S') :
    let _ := scalarTower P.params P.layer.le
    (M.proj (g • z)).hom ((M.a g).val s) = (M.proj z).hom s := by
  let _ := scalarTower P.params P.layer.le
  let _ := lab.scalar.action
  rw [M.joint.act]
  change (M.proj z).hom ((M.a g).val.symm ((M.a g).val s)) = _
  rw [RingEquiv.symm_apply_apply]

theorem permutes (g : M.U) : ∃ τ : colorPerm w, ∀ z : M.Z, ∀ i,
    (M.base (g • z)).val (τ.val i) = (M.base z).val i := by
  obtain ⟨τ,h⟩ := lab.acts (M.a g)
  refine ⟨τ,fun z i => ?_⟩
  let _ := scalarTower P.params P.layer.le
  have t := M.equivariant g z (P.var i)
  rw [h] at t
  exact t

theorem onto :
    let _ := scalarTower P.params P.layer.le
    Surjective M.proj := by
  let _ := scalarTower P.params P.layer.le
  let _ := lab.scalar.action
  intro _ y
  obtain ⟨z,e⟩ := M.cover.surjective (forget _ (P.project y))
  obtain ⟨a,h⟩ := (lab.covering pos).apply_eq_iff_mem_orbit.mp
    (e.symm.trans (M.projects z).symm : (forget _ ∘ P.project) y = _)
  obtain ⟨g,rfl⟩ := M.joint.onto a
  exact ⟨_,(M.joint.act g z).trans h⟩

def ordered : Subgroup M.U where
  carrier := {g | ∀ z : M.Z, M.base (g • z) = M.base z}
  one_mem' z := by rw [one_smul]
  mul_mem' {g h} hg hh z := by rw [mul_smul,hg,hh]
  inv_mem' {g} hg z := by simpa only [smul_inv_smul] using (hg (g⁻¹ • z)).symm

theorem mem_ordered {g : M.U} {z : M.Z} (h : M.base (g • z) = M.base z) :
    g ∈ M.ordered := by
  obtain ⟨τ,t⟩ := M.permutes g
  have e (i) := (M.base z).2.1 ((congrFun (congrArg Subtype.val h) (τ.val i)).symm.trans (t z i))
  exact fun y => Subtype.ext (funext fun i => by simpa only [e] using t y i)

theorem ordered_cover : IsQuotientCoveringMap M.base M.ordered := by
  have loc : IsLocalHomeomorph M.base :=
    IsLocalHomeomorph.of_comp
      (show IsLocalHomeomorph (forget (colorPerm w) ∘ M.base) by
        rw [show forget (colorPerm w) ∘ M.base = M.r from funext M.projects]
        exact M.cover.isCoveringMap.isLocalHomeomorph) (marking _).loc M.base.continuous
  refine Specialization.regular loc (P.onto.comp M.onto) (fun g => M.cover.continuous_const_smul g.val)
    (fun y z => ?_) (fun g z e => Subtype.ext (M.cover.isCancelSMul.right_cancel _ _ z
      (e.trans (one_smul _ _).symm)))
  constructor
  · intro e
    obtain ⟨g,rfl⟩ := M.cover.apply_eq_iff_mem_orbit.mp
      ((M.projects y).symm.trans ((congrArg (forget _) e).trans (M.projects z)))
    exact ⟨⟨g,M.mem_ordered e⟩,rfl⟩
  rintro ⟨g,rfl⟩
  exact g.property z

end Refinement

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
