/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:48:04 +08:00
-/
import AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Part01
import CatLib.FusionCategory.Frobenius.CohomologyAction
import CatLib.FusionCategory.Frobenius.CocycleDescent
import CatLib.FusionCategory.Frobenius.VectorPlace

/-! # Comparing the geometric cocycle space in the curve trace formula

An affine curve is described by an arithmetic map and a presentation
of the geometric image by the quotient unramified outside the punctures.
The inertia condition is needed for surjectivity onto the cocycles of
the trace formula. The coefficient place acts semilinearly on both
vectors and cocycles.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Corestriction₂
open Module Matrix Classical
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {A M V : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ : ℕ}

/-- The curve may map to a larger group. Only the map on the geometric
group of this curve has to be surjective. -/
structure AffineCurve (i : M →* A) (p : ℕ) where
  k : Type
  K : Type
  [baseField : Field k]
  [finite : Finite k]
  [char : CharP k p]
  [field : Field K]
  [alg : Algebra k K]
  global : B.IsFunField k K
  Z : ValuationSubringSet K
  few : Z.Finite
  puncture : ∃ v ∈ Z, v ≠ ⊤
  map : GK K →* A
  cont : Continuous map
  unr : ∀ g ∈ InertiaOff₂ Z, map g = 1
  geom : GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)) →* M
  continuous : Continuous geom
  onto : Function.Surjective geom
  lift : ∀ g, i (geom g) = map g.val
  generators : (geom.ker : Set (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)))) ⊆ closure (Subgroup.normalClosure
    {g : GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K)) | g.val ∈ InertiaOff₂ Z} :
      Set (GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK K))))

attribute [instance] AffineCurve.baseField AffineCurve.finite AffineCurve.char
  AffineCurve.field AffineCurve.alg

namespace AffineCurve

variable {i : M →* A} (C : AffineCurve i p)
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ) (ρ : Representation ℂ A V)
local notation "I" => Fin (finrank ℂ V)
local notation "Γ" => GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK C.K))
local notation "L" => PadicAlgCl ℓ

/-- The representation in the trace formula, whose dual has coefficients ρ. -/
def dualMatrix (g : GK C.K) : Matrix I I L :=
  (matrixPlace V κ (ρ (C.map g⁻¹))).transpose

theorem du_matrix (g : GK C.K) :
    du (C.dualMatrix κ ρ) g = matrixPlace V κ (ρ (C.map g)) := by
  simp only [du,dualMatrix,inv_inv,transpose_transpose]

theorem du_geom (g : Γ) (v : V) :
    du (C.dualMatrix κ ρ) g *ᵥ vectorPlace V κ v =
      vectorPlace V κ (pull ρ i (C.geom g) v) := by
  rw [du_matrix,← vectorPlace_apply,← C.lift]
  rfl

abbrev Cycles := GeometricCocycles₂ p ⊤ C.Z (C.dualMatrix κ ρ)

variable (N : NormalInclusion i)

def liftCocycle (z : adicCocycles κ.toRingHom (pull ρ i)) : C.Cycles κ ρ := by
  let f := fun g : Γ => vectorPlace V κ (adicCocycles.eval (C.geom g) z)
  have c : Continuous f := (continuous_vectorPlace κ _).mpr
    ((adicCocycles.continuous z).comp C.continuous)
  have u : ∀ g : Γ, g.val ∈ InertiaOff₂ C.Z → f g = 0 := by
    intro g hg
    have e : C.geom g = 1 := N.injective (by rw [C.lift,C.unr _ hg,map_one])
    simp only [f,e,adicCocycles.eval_one,map_zero]
  have h (g k : Γ) : f (g*k) = f g + du (C.dualMatrix κ ρ) g *ᵥ f k := by
    simp only [f,C.du_geom,map_mul,adicCocycles.law,map_add]
    rw [add_comm]
  exact ⟨_,extend_zero_mem_geometricCocycles f c u h⟩

theorem lift_eval (z : adicCocycles κ.toRingHom (pull ρ i)) (g : Γ) :
    (C.liftCocycle κ ρ N z).val g.val =
      vectorPlace V κ (adicCocycles.eval (C.geom g) z) := dite_eq_left g.property

def liftMap : adicCocycles κ.toRingHom (pull ρ i) →ₛₗ[(κ : ℂ →+* L)] C.Cycles κ ρ where
  toFun := C.liftCocycle κ ρ N
  map_add' z w := by
    apply geometricCocycle_ext
    intro g
    change (C.liftCocycle κ ρ N (z+w)).val g.val =
      (C.liftCocycle κ ρ N z).val g.val + (C.liftCocycle κ ρ N w).val g.val
    rw [lift_eval,lift_eval,lift_eval,map_add,map_add]
  map_smul' a z := by
    apply geometricCocycle_ext
    intro g
    change (C.liftCocycle κ ρ N (a • z)).val g.val =
      κ a • (C.liftCocycle κ ρ N z).val g.val
    rw [lift_eval,lift_eval,map_smul,map_smulₛₗ]
    rfl

theorem lift_injective : Function.Injective (C.liftMap κ ρ N) := by
  intro z w e
  apply adicCocycles.ext
  intro g
  obtain ⟨g,rfl⟩ := C.onto g
  apply (vectorPlace V κ).injective
  rw [← C.lift_eval κ ρ N,← C.lift_eval κ ρ N]
  exact congrArg (fun t : C.Cycles κ ρ => t.val g.val) e

variable [T2Space M]

theorem lift_surjective : Function.Surjective (C.liftMap κ ρ N) := by
  intro z
  obtain ⟨c,_,u,h⟩ := mem_geometricCocycles.mp z.property
  let v := fun g : Γ => (vectorPlace V κ).symm (z.val g.val)
  have b (g : Γ) : vectorPlace V κ (v g) = z.val g.val := (vectorPlace V κ).apply_symm_apply _
  have t : PlaceContinuous κ.toRingHom v := by
    apply (continuous_vectorPlace κ v).mp
    simp only [b]
    exact c.comp_continuous continuous_subtype_val fun g => g.property
  have law (g k : Γ) : v (g*k) = pull (pull ρ i) C.geom g (v k) + v g := by
    apply (vectorPlace V κ).injective
    change vectorPlace V κ (v (g*k)) = vectorPlace V κ (pull ρ i (C.geom g) (v k) + v g)
    rw [b,map_add,← C.du_geom,b,b,add_comm]
    exact h _ g.property _ k.property
  let y : adicCocycles κ.toRingHom (pull (pull ρ i) C.geom) :=
    ⟨⟨v,(groupCohomology.mem_cocycles₁_iff _).mpr law⟩,t⟩
  have k : ∀ g ∈ C.geom.ker, adicCocycles.eval g y = 0 := by
    refine adicCocycles.vanish_of_generators C.geom ?_ C.generators y ?_
    · intro g hg
      apply N.injective
      rw [C.lift,C.unr _ hg,map_one]
    · intro g hg
      change (vectorPlace V κ).symm (z.val g.val) = 0
      rw [u _ hg,map_zero]
  have : CompactSpace (Γ) := CocycleTracePart01.cpt (show IsOpenGaloisSubgroup₂
    (⊤ : Subgroup (GK C.K)) from isOpen_univ)
  obtain ⟨w,e⟩ := adicCocycles.descend C.geom C.continuous C.onto y k
  refine ⟨w,geometricCocycle_ext fun g => ?_⟩
  change (C.liftCocycle κ ρ N w).val g.val = _
  rw [lift_eval,e]
  exact b g

def equiv : adicCocycles κ.toRingHom (pull ρ i) ≃ₛₗ[(κ : ℂ →+* L)] C.Cycles κ ρ :=
  LinearEquiv.ofBijective (C.liftMap κ ρ N) ⟨C.lift_injective κ ρ N,C.lift_surjective κ ρ N⟩

theorem equiv_eval (z : adicCocycles κ.toRingHom (pull ρ i)) (g : Γ) :
    (C.equiv κ ρ N z).val g.val =
      vectorPlace V κ (adicCocycles.eval (C.geom g) z) := C.lift_eval κ ρ N z g

variable [CompactSpace M] [T2Space A] [IsTopologicalGroup A]

/-- Arithmetic conjugation on the geometric cocycles agrees with the
coefficient action used to define continuous cohomology. -/
theorem intertwine (F : GK C.K) (T : End L (C.Cycles κ ρ))
    (hT : ∀ z g, (T z).val g = du (C.dualMatrix κ ρ) F *ᵥ z.val (F⁻¹ * g * F))
    (z : adicCocycles κ.toRingHom (pull ρ i)) :
    C.equiv κ ρ N ((N.coefficients ρ).z1 κ.toRingHom (C.map F) z) = T (C.equiv κ ρ N z) := by
  apply geometricCocycle_ext
  intro g
  have h : F⁻¹ * g.val * F ∈ GeometricGaloisSubgroup₇ p (⊤ : Subgroup (GK C.K)) := by
    simpa only [inv_inv] using conj_mem_geometricSubgroup_of_mem
      (a := F⁻¹) g.property (Subgroup.mem_top _)
  let u : Γ := ⟨F⁻¹ * g.val * F,h⟩
  have eq : C.geom u = N.action (C.map F)⁻¹ (C.geom g) := by
    apply N.injective
    rw [N.conjugate,C.lift,C.lift,inv_inv]
    change C.map (F⁻¹ * g.val * F) = _
    rw [map_mul,map_mul,map_inv]
  rw [C.equiv_eval,hT,C.du_matrix,CoefficientAction.z1_apply,
    NormalInclusion.coefficients_act,← eq,vectorPlace_apply]
  exact congrArg (matrixPlace V κ (ρ (C.map F))).mulVec (C.equiv_eval κ ρ N z u).symm

end AffineCurve
end CatLib.Frobenius.Gln
