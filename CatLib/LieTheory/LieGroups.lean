/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

@[expose] public section

namespace CatLib.LieTheory

open scoped Topology Manifold ContDiff

/-- Conjugation preserves the component of the identity of a topological group `G`. -/
theorem identityComponent_normal (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : (Subgroup.connectedComponentOfOne G).Normal := by
  constructor
  intro x hx g
  have hConj : Continuous (fun a : G ↦ g * a * g⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  change g * x * g⁻¹ ∈ connectedComponent (1 : G)
  simpa using hConj.mapsTo_connectedComponent 1 (show x ∈ connectedComponent (1 : G) from hx)

/-- The stabilizer of `x` in a continuous action on a T₁ space is a closed subset of `G`. -/
theorem isClosed_point_stabilizer (G : Type*) {X : Type*}
    [Group G] [TopologicalSpace G] [TopologicalSpace X] [T1Space X]
    [MulAction G X] [ContinuousSMul G X] (x : X) : IsClosed (MulAction.stabilizer G x : Set G) :=
  (isClosed_singleton (X := X) (x := x)).preimage
    (continuous_id.smul (continuous_const : Continuous (fun _ : G ↦ x)))

/-- A neighborhood `U` of the identity generates a connected topological group `G`. -/
theorem closure_eq_top_of_identity_nhds {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] {U : Set G} (hU : U ∈ 𝓝 1) :
    Subgroup.closure U = ⊤ := by
  let H := Subgroup.closure U
  have hOpen : IsOpen (H : Set G) :=
    H.isOpen_of_mem_nhds (Filter.mem_of_superset hU Subgroup.subset_closure)
  exact Subgroup.coe_eq_univ.mp
    (IsClopen.eq_univ ⟨H.isClosed_of_isOpen hOpen, hOpen⟩ ⟨1, H.one_mem⟩)

/-- Group homomorphisms `f` and `g` from a connected topological group agree everywhere
if they agree on a neighborhood of its identity. -/
theorem hom_eq_of_eq_near_one {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] [Monoid M] (f g : G →* M)
    (h : f =ᶠ[𝓝 1] g) : f = g :=
  MonoidHom.eq_of_eqOn_dense (closure_eq_top_of_identity_nhds h) (fun _ hx ↦ hx)

/-- The winding with irrational slope `α` meets every nonempty open set of the unit two-torus. -/
theorem denseRange_irrational_winding {α : ℝ} (hα : Irrational α) :
    DenseRange (fun t : ℝ ↦ ((t : AddCircle (1 : ℝ)), (↑(α * t) : AddCircle (1 : ℝ)))) := by
  have hOrbit : DenseRange (fun n : ℤ ↦ n • (α : AddCircle (1 : ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hα)
  rintro ⟨x, y⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  let c : AddCircle (1 : ℝ) := ↑(α * t)
  let fiber : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    fun z ↦ (↑t, z + c)
  have hContinuous : Continuous fiber := continuous_const.prodMk (continuous_id.add_const c)
  have hLimit := mem_closure_image hContinuous.continuousAt (hOrbit (y - c))
  have hSubset : fiber '' Set.range (fun n : ℤ ↦ n • (α : AddCircle (1 : ℝ))) ⊆
      Set.range (fun s : ℝ ↦ ((s : AddCircle (1 : ℝ)), (↑(α * s) : AddCircle (1 : ℝ)))) := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨(n : ℝ) + t, ?_⟩
    have hn : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨n, by simp⟩
    apply Prod.ext
    · simp only [AddCircle.coe_add, hn, zero_add, fiber]
    · simp [mul_add, mul_comm α (n : ℝ), ← zsmul_eq_mul, fiber, c]
  simpa [fiber] using closure_mono hSubset hLimit

/-- At any point `g`, the value of a left-invariant field `V` is the left translate
of its value at the identity. Invariance is expressed using the pullback by each left translation. -/
theorem leftInvariantField_eq_extension
    {𝕜 E H G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I (minSmoothness 𝕜 3) G] (V : (g : G) → TangentSpace I g)
    (hinv : ∀ a : G, VectorField.mpullback I I (a * ·) V = V) :
    mulInvariantVectorField (I := I) (V 1) = V := by
  funext g
  rw [mulInvariantVectorField_eq_mpullback, hinv]

/-- Along the line spanned by a real matrix `X`, adding times `s` and `t` multiplies
the two matrix exponentials. -/
theorem matrix_exp_add_time {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (t • X) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right t)

/-- The smooth curve `γ` is a one-parameter subgroup of `G` with initial velocity
`v` when it carries addition of parameters to multiplication, starts at the identity,
and its differential at zero sends the unit tangent of the scalar field to `v`. -/
def IsOneParameterSubgroupWithVelocity
    {𝕜 E H G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (γ : 𝕜 → G) (v : GroupLieAlgebra I G) : Prop :=
  ContMDiff 𝓘(𝕜) I ∞ γ ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
    ∃ h : γ 0 = 1, (h ▸ mfderiv 𝓘(𝕜) I γ 0 (1 : 𝕜) : TangentSpace I (1 : G)) = v

/-- For continuous linear endomorphisms `A` and `B`, their linear vector fields have
bracket `B (A x) - A (B x)` at `x` in Mathlib's convention. Reversing the arguments
gives the commutator used for the infinitesimal action in Kirillov §3.5. -/
theorem bracket_linear_fields {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (x : E) :
    VectorField.lieBracket ℝ A B x = B (A x) - A (B x) := by
  simp [VectorField.lieBracket]

/-- The Lie group morphism `F` integrates the Lie algebra morphism `φ` when its
differential at the identity sends each tangent vector `v` to `φ v`.
The models `I` and `J` specify the tangent spaces of the two groups. -/
def IntegratesLieHom
    {𝕜 E E' H H' G G' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
    [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'}
    [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
    [LieGroup I (minSmoothness 𝕜 3) G] [LieGroup J (minSmoothness 𝕜 3) G']
    (F : ContMDiffMonoidMorphism I J ∞ G G')
    (φ : GroupLieAlgebra I G →ₗ⁅𝕜⁆ GroupLieAlgebra J G') : Prop :=
  ∀ v : GroupLieAlgebra I G, (map_one F ▸ mfderiv I J F 1 v : TangentSpace J (1 : G')) = φ v

section RightInvariant

variable {𝕜 E H G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace G] [ChartedSpace H G]
    [Group G]
/-- Right translation extends `v : T₁G` to the field `g ↦ d(R_g)₁ v`. -/
noncomputable def rightInvariantField (v : GroupLieAlgebra I G) (g : G) : TangentSpace I g :=
  mfderiv I I (· * g) (1 : G) v
/-- At the identity, the right-translated field recovers its initial vector `v`. -/
theorem rightInvariantField_one [IsManifold I 1 G] (v : GroupLieAlgebra I G) : rightInvariantField v (1 : G) = v := by
  have h : (fun g : G ↦ g * 1) = id := funext mul_one
  unfold rightInvariantField
  erw [h, mfderiv_id]
  rfl
set_option backward.isDefEq.respectTransparency false in
/-- Right translation of the field value at `g` by `a` gives its value at `g * a`.
This is the differential of `R_(g*a) = R_a ∘ R_g` (Kirillov, Proposition 3.27). -/
theorem rightInvariantField_mul [LieGroup I 1 G] (v : GroupLieAlgebra I G) (g a : G) :
    mfderiv I I (· * a) g (rightInvariantField v g) = rightInvariantField v (g * a) := by
  have h : (fun x : G ↦ x * (g * a)) = (· * a) ∘ (· * g) := funext (fun x ↦ (mul_assoc x g a).symm)
  unfold rightInvariantField
  rw [h, mfderiv_comp (I' := I) _ mdifferentiable_mul_right.mdifferentiableAt
    mdifferentiable_mul_right.mdifferentiableAt]
  let D : G → E →L[𝕜] E := fun p ↦ mfderiv I I (· * a) p
  exact congrArg (fun p ↦ D p (mfderiv I I (· * g) 1 v)) (one_mul g).symm
/-- Every field preserved by right translation is the extension of `V 1`
(Kirillov, Theorem 2.27). -/
theorem rightInvariantField_eq_extension (V : (g : G) → TangentSpace I g)
    (h : ∀ g a : G, mfderiv I I (· * a) g (V g) = V (g * a)) :
    rightInvariantField (V 1) = V := by
  funext g
  have he := h 1 g
  change mfderiv I I (· * g) 1 (V 1) = V g
  exact he.trans (congrArg (fun p ↦ (V p : E)) (one_mul g))
end RightInvariant

end CatLib.LieTheory
