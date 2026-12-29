/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:29:50 +08:00
-/
module

public import CatLib.FusionCategory.CondensableTransport
public import CatLib.FusionCategory.InvertibleSummand
public import CatLib.FusionCategory.Pointed.GroupTheoretical
public import CatLib.Models.GradedVec.Twist.BraidedSubgroup
public import CatLib.Models.GradedVec.Twist.BraidedClassification

/-! # Connected étale algebras on a prescribed set of lines

A connected étale algebra with the indicated homogeneous dimensions
is isomorphic as an algebra to a twisted subgroup algebra. The necessary
nonvanishing of each multiplication coefficient follows from simplicity
of the free module on a homogeneous line.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.SubgroupAlgebra
open CategoryTheory MonoidalCategory AbelianThreeCocycle
open scoped Classical MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
universe u
variable {k G : Type u} [Field k] [CommGroup G] [Finite G]
    (v : cocycles G kˣ) {H K : Subgroup G}
local notation "hω" => Laws.pentagon v.property
local instance : BraidedCategory (Vec v) := twistedBraiding v.property

/-- Reconstruction of the algebra, including its unit, on prescribed
homogeneous lines. -/
theorem present_etale {X : Vec v} [MonObj X] (h : IsConnectedEtaleAlgebraObject k X)
    (dim : ∀ g : G, Module.finrank k (X.obj.obj ⟨g⟩) = if g ∈ H then 1 else 0) :
    ∃ (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain v.val.1 H ψ),
      IsCommMonObj (algebra H (Set.toFinite _) ψ hψ hω).X ∧
      Nonempty (Mon.mk X ≅ algebra H (Set.toFinite _) ψ hψ hω) := by
  let Y : Vec v := supportedLines k (H : Set G) (Set.toFinite _)
  let e : X ≅ Y := isoSupportedLines k X (H : Set G) (Set.toFinite _) dim
  let m := MonObj.ofIso e
  have et : IsConnectedEtaleAlgebraObject k Y := h.of_iso e
  let j (a : H) : (show Vec v from line k a.val) ⟶ Y := basisInclusion H (Set.toFinite _) a
  have nz (a : H) : j a ≠ 0 := basisInclusion_ne_zero H (Set.toFinite _) a
  have inv (a : H) : IsTensorInvertible (show Vec v from line k a.val) :=
    TwistedGradedVec.pointed v.val.1 hω _ (simple_line k a.val)
  obtain ⟨ψ,hψ,eq⟩ := exists_cochain_of_algebra H (Set.toFinite _) hω m (fun a b z =>
    et.mul_ne_zero_of_invertible_summand (inv a) (nz a) (nz b)
      (basis_product_zero H (Set.toFinite _) m.mul.hom a b z))
  refine ⟨ψ,hψ,?_,?_⟩
  · exact eq ▸ et.1.1
  · change Nonempty (Mon.mk X ≅ @Mon.mk (Vec v) _ _ Y (algebra H (Set.toFinite _) ψ hψ hω).mon)
    rw [← eq]
    exact ⟨Mon.mkIso' e⟩

/-- The order of the supports gives a genuine map between the algebras
even though their independently chosen structure coefficients can differ. -/
theorem etale_le [IsAlgClosed k] {X Y : Vec v} [MonObj X] [MonObj Y]
    (hx : IsConnectedEtaleAlgebraObject k X) (hy : IsConnectedEtaleAlgebraObject k Y)
    (dx : ∀ g : G, Module.finrank k (X.obj.obj ⟨g⟩) = if g ∈ H then 1 else 0)
    (dy : ∀ g : G, Module.finrank k (Y.obj.obj ⟨g⟩) = if g ∈ K then 1 else 0)
    (le : H ≤ K) : CondensableAlgebraClass.of hx ≤ CondensableAlgebraClass.of hy := by
  obtain ⟨_,hψ,c,⟨e⟩⟩ := present_etale v hx dx
  obtain ⟨_,hφ,d,⟨f⟩⟩ := present_etale v hy dy
  obtain ⟨i⟩ := nonempty_hom_of_le v hψ hφ le c d
  let a : Mon.mk X ⟶ Mon.mk Y := e.hom ≫ i ≫ f.inv
  exact (CondensableAlgebraClass.of_le_of_iff hx hy).mpr ⟨a.hom,a.isMonHom_hom⟩

/-- Any isotropic subgroup is realized with multiplicity one in exactly its
degrees by a connected commutative separable algebra. -/
theorem realize_etale [IsAlgClosed k] [CharZero k]
    (diag : ∀ g : H, v.val.2 g g = 1) :
    ∃ (X : Vec v) (_ : MonObj X), IsConnectedEtaleAlgebraObject k X ∧
      ∀ g : G, Module.finrank k (X.obj.obj ⟨g⟩) = if g ∈ H then 1 else 0 := by
  obtain ⟨ψ,hψ,comm⟩ := exists_comm v diag
  let A : Mon (Vec v) := algebra H (Set.toFinite _) ψ hψ hω
  have d (g : G) : Module.finrank k (A.X.obj.obj ⟨g⟩) = if g ∈ H then 1 else 0 :=
    supportedLines_finrank k (H : Set G) (Set.toFinite _) g
  refine ⟨A.X,A.mon,⟨⟨comm, GroupTheoreticalCategory.separable hω H ψ hψ⟩,?_⟩,d⟩
  let e := Linear.homCongr k (TwistedGradedVec.lineUnitIso v.val.1 hω).symm (Iso.refl A.X)
  exact (e.trans (fromLineLinearEquiv A.X 1)).finrank_eq.trans ((d 1).trans (ite_eq_left H.one_mem))

end CatLib.GradedVec.SubgroupAlgebra
