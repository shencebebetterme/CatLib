/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:29:50 +08:00
-/
module

public import CatLib.FusionCategory.CondensableTransport
public import CatLib.FusionCategory.InvertibleProducts
public import CatLib.CategoryTheory.Monoidal.CommMonTransport
public import CatLib.FusionCategory.EtaleTrace
public import CatLib.Models.GradedVec.Twist.SubgroupRegular
public import CatLib.Models.GradedVec.Twist.BraidedSubgroup
public import CatLib.Models.GradedVec.Twist.IsotropicTrace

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
set_option maxHeartbeats 450000
universe u
variable {k G : Type u} [Field k] [CommGroup G] [Finite G]
    (v : cocycles G kˣ) {H K : Subgroup G}
local notation "hω" => Laws.pentagon v.property
local instance : BraidedCategory (Vec v) := twistedBraiding v.property

/-- Reconstruction of the algebra, including its unit, on prescribed
homogeneous lines. -/
theorem present_of_nonzero {X : Vec v} [MonObj X] [IsCommMonObj X] (h : NonzeroInvertibleProducts X)
    (dim : ∀ g : G, Module.finrank k (X.obj.obj ⟨g⟩) = if g ∈ H then 1 else 0) :
    ∃ (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain v.val.1 H ψ),
      IsCommMonObj (algebra H (Set.toFinite _) ψ hψ hω).X ∧
      Nonempty (Mon.mk X ≅ algebra H (Set.toFinite _) ψ hψ hω) := by
  let Y : Vec v := supportedLines k (H : Set G) (Set.toFinite _)
  let e : X ≅ Y := isoSupportedLines k X (H : Set G) (Set.toFinite _) dim
  let m := MonObj.ofIso e
  have et : NonzeroInvertibleProducts Y := h.of_mono (Mon.mkIso' e).inv.hom
  let j (a : H) : (show Vec v from line k a.val) ⟶ Y := basisInclusion H (Set.toFinite _) a
  have nz (a : H) : j a ≠ 0 := basisInclusion_ne_zero H (Set.toFinite _) a
  have inv (a : H) : IsTensorInvertible (show Vec v from line k a.val) :=
    TwistedGradedVec.pointed v.val.1 hω _ (simple_line k a.val)
  obtain ⟨ψ,hψ,eq⟩ := exists_cochain_of_algebra H (Set.toFinite _) hω m (fun a b z =>
    et (inv a) (nz a) (nz b)
      (basis_product_zero H (Set.toFinite _) m.mul.hom a b z))
  refine ⟨ψ,hψ,?_,?_⟩
  · have c : IsCommMonObj Y := IsCommMonObj.of_epi_tensor e.hom
    exact eq ▸ c
  · change Nonempty (Mon.mk X ≅ @Mon.mk (Vec v) _ _ Y (algebra H (Set.toFinite _) ψ hψ hω).mon)
    rw [← eq]
    exact ⟨Mon.mkIso' e⟩

/-- Étaleness guarantees the nonzero products required in reconstruction. -/
theorem present_etale {X : Vec v} [MonObj X] (h : IsConnectedEtaleAlgebraObject k X)
    (dim : ∀ g : G, Module.finrank k (X.obj.obj ⟨g⟩) = if g ∈ H then 1 else 0) :
    ∃ (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain v.val.1 H ψ),
      IsCommMonObj (algebra H (Set.toFinite _) ψ hψ hω).X ∧
      Nonempty (Mon.mk X ≅ algebra H (Set.toFinite _) ψ hψ hω) := by
  let := h.1.1
  exact present_of_nonzero v h.nonzeroInvertibleProducts dim

/-- The order of the supports gives a genuine map between the algebras
even though their independently chosen structure coefficients can differ. -/
theorem hom_of_support_le [IsAlgClosed k] {X Y : Vec v} [MonObj X] [MonObj Y]
    (hx : IsConnectedEtaleAlgebraObject k X) [IsCommMonObj Y] (hy : NonzeroInvertibleProducts Y)
    (dx : ∀ g : G, Module.finrank k (X.obj.obj ⟨g⟩) = if g ∈ H then 1 else 0)
    (dy : ∀ g : G, Module.finrank k (Y.obj.obj ⟨g⟩) = if g ∈ K then 1 else 0)
    (le : H ≤ K) : Nonempty (Mon.mk X ⟶ Mon.mk Y) := by
  obtain ⟨_,hψ,c,⟨e⟩⟩ := present_etale v hx dx
  obtain ⟨_,hφ,d,⟨f⟩⟩ := present_of_nonzero v hy dy
  obtain ⟨i⟩ := nonempty_hom_of_le v hψ hφ le c d
  exact ⟨e.hom ≫ i ≫ f.inv⟩

theorem etale_le [IsAlgClosed k] {X Y : Vec v} [MonObj X] [MonObj Y]
    (hx : IsConnectedEtaleAlgebraObject k X) (hy : IsConnectedEtaleAlgebraObject k Y)
    (dx : ∀ g : G, Module.finrank k (X.obj.obj ⟨g⟩) = if g ∈ H then 1 else 0)
    (dy : ∀ g : G, Module.finrank k (Y.obj.obj ⟨g⟩) = if g ∈ K then 1 else 0)
    (le : H ≤ K) : CondensableAlgebraClass.of hx ≤ CondensableAlgebraClass.of hy := by
  let := hy.1.1
  obtain ⟨a⟩ := hom_of_support_le v hx hy.nonzeroInvertibleProducts dx dy le
  exact (CondensableAlgebraClass.of_le_of_iff hx hy).mpr ⟨a.hom,a.isMonHom_hom⟩

/-- For an isotropic subgroup the order is the only obstruction to
separability. The ground field need not be algebraically closed. -/
theorem realize_etale_iff (diag : ∀ g : H, v.val.2 g g = 1) :
    (∃ (X : Vec v) (_ : MonObj X), IsConnectedEtaleAlgebraObject k X ∧
      ∀ g : G, Module.finrank k (X.obj.obj ⟨g⟩) = if g ∈ H then 1 else 0) ↔
        (Nat.card H : k) ≠ 0 := by
  obtain ⟨ψ,hψ,comm⟩ := exists_comm v diag
  constructor
  · rintro ⟨X,m,hx,d⟩ h
    exact hx.drinfeldTrace_ne_zero (by rw [drinfeld_trace_lines v diag ψ hψ X d, h, zero_smul])
  intro order
  let A : Mon (Vec v) := algebra H (Set.toFinite _) ψ hψ hω
  have d (g : G) : Module.finrank k (A.X.obj.obj ⟨g⟩) = if g ∈ H then 1 else 0 :=
    supportedLines_finrank k (H : Set G) (Set.toFinite _) g
  let : Simple (RightModules.regular A.X) := simple_regular H (Set.toFinite _) ψ hω hψ
  let : IsCommMonObj A.X := comm
  have sep : IsSeparableAlgebraObject A.X := by
    apply FrobeniusPairing.separable_of_drinfeldTrace k A
    let := FusionCategory.simpleUnit (C := Vec v) k
    rw [drinfeld_trace_lines v diag ψ hψ A.X d]
    exact smul_ne_zero order (id_nonzero _)
  refine ⟨A.X,A.mon,⟨⟨comm,sep⟩,?_⟩,d⟩
  let e := Linear.homCongr k (TwistedGradedVec.lineUnitIso v.val.1 hω).symm (Iso.refl A.X)
  exact (e.trans (fromLineLinearEquiv A.X 1)).finrank_eq.trans ((d 1).trans (ite_eq_left H.one_mem))

/-- In characteristic zero every isotropic subgroup is realized. -/
theorem realize_etale [CharZero k] (diag : ∀ g : H, v.val.2 g g = 1) :
    ∃ (X : Vec v) (_ : MonObj X), IsConnectedEtaleAlgebraObject k X ∧
      ∀ g : G, Module.finrank k (X.obj.obj ⟨g⟩) = if g ∈ H then 1 else 0 :=
  (realize_etale_iff v diag).mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

end CatLib.GradedVec.SubgroupAlgebra
