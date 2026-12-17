/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:39:41 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.GroupTheoretical
public import CatLib.FusionCategory.Frobenius.FreeBimodule
public import CatLib.Models.GradedVec.LineTensorFiber
public import CatLib.GroupTheory.DoubleCosetSupport
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects

/-! # Degrees in tensor products of twisted subgroup bimodules

Every nonzero degree of P gives a split inclusion of a free line into
its underlying right module. Applying relative tensor by Q shows that
the expected products of degrees survive passage to the balanced quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra
open DoubleCosetSupport Frobenius.Hochschild
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "q" => DoubleCoset.mk H H

variable {P Q : GroupTheoreticalCategory hω H ψ hψ} {x y : G}

/-- A nonzero homogeneous component of a twisted subgroup bimodule. -/
def HasDegree (P : D) (x : G) := Nontrivial (P.X.obj.obj ⟨x⟩)

theorem hasDegree_iff_hom (P : D) (x : G) :
    HasDegree P x ↔ Nontrivial (freeBimod (Alg).X (L x) ⟶ P) :=
  ((freeBimodHomEquiv (Alg).X (L x) P).trans (GradedVec.fromLineEquiv P.X x)).nontrivial_congr.symm

theorem hasDegree_unit (x : G) :
    HasDegree (𝟙_ D) x ↔ x ∈ H := by
  change Nontrivial (PLift (x ∈ H) → k) ↔ x ∈ H
  constructor
  · intro n
    by_contra h
    let : IsEmpty (PLift (x ∈ H)) := ⟨fun a => h a.down⟩
    exact not_nontrivial_iff_subsingleton.mpr inferInstance n
  · intro h
    let : Nonempty (PLift (x ∈ H)) := ⟨⟨h⟩⟩
    infer_instance

omit [Finite G] in
theorem degree_of_retract {X Y : T} (r : Retract X Y)
    (h : Nontrivial (X.obj.obj ⟨x⟩)) : Nontrivial (Y.obj.obj ⟨x⟩) := by
  let t := r.map (GradedVec.eval k x)
  by_contra! e
  have z : IsZero ((GradedVec.eval k x).obj Y) := ModuleCat.isZero_iff_subsingleton.mpr e
  exact not_nontrivial_iff_subsingleton.mpr (ModuleCat.isZero_iff_subsingleton.mp
    (IsZero.of_mono t.i z)) h

theorem HasDegree.of_retract (a : HasDegree P x) (r : Retract P Q) : HasDegree Q x :=
  degree_of_retract (r.map (Bimod.forget (Alg) (B := Alg))) a

/-- The support of the balanced product contains the product of supports. -/
theorem HasDegree.mul (a : HasDegree P x) (b : HasDegree Q y) : HasDegree (P ⊗ Q) (x*y) := by
  let R := RightModules.regular (Alg).X
  let M := Bimodule.right P
  let F := (rightModuleMonad (Alg).X).free
  let : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
  let : Simple (F.obj (L x)) := TwistedGradedVec.simple_freeLine ω hω (Alg).X x
  let : Nontrivial (F.obj (L x) ⟶ M) :=
    (TwistedGradedVec.freeLineHomEquiv ω hω (Alg).X x M).nontrivial_congr.mpr a
  obtain ⟨f,nz⟩ := exists_ne (0 : F.obj (L x) ⟶ M)
  obtain ⟨g,e⟩ := ((semisimple_indecomposable hω H ψ hψ).1 M).simple_map_retract nz
  let r : Retract (F.obj (L x)) M := ⟨f,g,e⟩
  let t := (r.map (tensorByBimodule Q)).map (rightModuleMonad (Alg).X).forget
  let l := tensorByBimodule.underlyingLineator Q R (L x)
  let u : ((tensorByBimodule Q).obj R).A ≅ Q.X :=
    (Bimod.forget (Alg) (B := Alg)).mapIso (Bimod.leftUnitorBimod Q)
  let i := whiskerLeftIso (L x) u.symm ≪≫ l
  exact degree_of_retract ((Retract.ofIso i).trans t)
    (show Nontrivial (((L x) ⊗ Q.X).obj.obj ⟨x*y⟩) from
      (GradedVec.lineLeftFiber Q.X.obj (show x*y=x*y from rfl)).toEquiv.nontrivial_congr.mp b)

theorem HasDegree.transport (a : HasDegree P x) (e : q x = q y) : HasDegree P y := by
  obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.eq.mp e
  have t := ((hasDegree_unit (hω := hω) (hψ := hψ) u).mpr hu).mul a
  exact (t.mul ((hasDegree_unit (hω := hω) (hψ := hψ) v).mpr hv)).of_retract
    (.ofIso ((ρ_ _ ) ≪≫ (λ_ _)))

/-- A homogeneous component in the relative tensor comes from a pair of
homogeneous components before balancing. -/
theorem hasDegree_tensor_iff :
    HasDegree (P ⊗ Q) x ↔ ∃ a b, HasDegree P a ∧ HasDegree Q b ∧ a*b = x := by
  refine ⟨fun h => ?_, fun ⟨_,_,a,b,eq⟩ => eq ▸ a.mul b⟩
  let π := tensorByBimodule.π Q (Bimodule.right P)
  let := FusionCategory.projective k (P ⊗ Q).X
  let r : Retract (P ⊗ Q).X (P.X ⊗ Q.X) :=
    ⟨Projective.factorThru (𝟙 _) π,π,Projective.factorThru_comp ..⟩
  obtain ⟨a,ha,b,hb,e⟩ := GradedVec.support_tensor_subset P.X.obj Q.X.obj
    (show x ∈ GradedVec.support k G (P.X ⊗ Q.X).obj from degree_of_retract r h)
  exact ⟨a,b,ha,hb,e⟩

variable [IsAlgClosed k] [CharZero k]

/-- Nonzero simple bimodules have a nonempty homogeneous support. -/
theorem exists_degree (P : D) [Simple P] : ∃ x, HasDegree P x := by
  by_contra! miss
  apply id_nonzero P
  apply Bimod.Hom.ext
  apply ObjectProperty.hom_ext (GradedVec.IsFinite k G)
  apply NatTrans.ext
  funext ⟨g⟩
  apply ModuleCat.hom_ext
  ext v
  exact (not_nontrivial_iff_subsingleton.mp (miss g)).elim _ _

/-- Simplicity forces every occupied degree to lie in the same double coset. -/
theorem HasDegree.unique [Simple P] (a : HasDegree P x) (b : HasDegree P y) : q x = q y := by
  let V : D := freeBimod (Alg).X (L x)
  let : Nontrivial (V ⟶ P) := (hasDegree_iff_hom P x).mp a
  obtain ⟨f,hf⟩ := exists_ne (0 : V ⟶ P)
  let := epi_of_nonzero_to_simple hf
  let := FusionCategory.projective k P
  let r : Retract P V := ⟨Projective.factorThru (𝟙 P) f,f,Projective.factorThru_comp ..⟩
  have m : y ∈ GradedVec.support k G (((Alg).X ⊗ L x) ⊗ (Alg).X).obj := b.of_retract r
  obtain ⟨w,hw,v,hv,rfl⟩ := GradedVec.support_tensor_subset _ _ m
  obtain ⟨u,hu,t,ht,rfl⟩ := GradedVec.support_tensor_subset _ _ hw
  have e : x = t := by
    by_contra ne
    exact not_nontrivial_iff_subsingleton.mpr (GradedVec.line_off k ne) ht
  subst t
  exact DoubleCoset.eq.mpr ⟨u,(hasDegree_unit (hω := hω) (hψ := hψ) u).mp hu,
    v,(hasDegree_unit (hω := hω) (hψ := hψ) v).mp hv,rfl⟩

end CatLib.GroupTheoreticalCategory
