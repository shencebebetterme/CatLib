/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:31:07 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleCenterEquivalence
public import CatLib.Models.GradedVec.Twist.ConjugationTensor
public import CatLib.FusionCategory.Center.Linear
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-! # The braided representation category of the DPR double

We use the finite right modules over D^ω(G). In flux coordinates the tensor product
has (M ⊗ N)_g = ⨁_{ab=g} M_a ⊗ N_b. The explicit recovery functor constructs this
module on the sum of these fibres. Its action and braiding are computed below on
the summands, with coefficients γ_x(a,b) and the translation U_b, respectively.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- The braided category of finite right D^ω(G)-modules, with tensor in flux coordinates. -/
abbrev Rep := Monoidal.Transported (centerEquivalence (h := h) (n := n)).symm

/-- The braided equivalence Z(Vec_G^ω) ≌ Repᵣ(D^ω(G)). Its object map is the
right module on ∏_a V_a recovered by evaluating the crossings with the lines. -/
abbrev braidedCenterEquivalence : Center (TwistedGradedVec ω h) ≌ Rep h n :=
  Monoidal.equivalenceTransported (centerEquivalence (h := h) (n := n)).symm

instance repPreadditive : Preadditive (Rep h n) :=
  inferInstanceAs (Preadditive (RightModules h n))

open scoped ModuleCat.Algebra in
instance repLinear : Linear k (Rep h n) := inferInstanceAs (Linear k (RightModules h n))

instance centerInverseLinear : (braidedCenterEquivalence h n).inverse.Linear k where
  map_smul a f := by
    apply Center.ext
    apply ObjectProperty.hom_ext (IsFinite k G)
    apply NatTrans.ext
    funext ⟨g⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact Subtype.ext rfl

instance centerForwardLinear : (braidedCenterEquivalence h n).functor.Linear k := by
  let : (braidedCenterEquivalence h n).symm.functor.Linear k := centerInverseLinear h n
  exact inferInstanceAs ((braidedCenterEquivalence h n).symm.inverse.Linear k)

instance centerInverseAdditive : (braidedCenterEquivalence h n).inverse.Additive where
  map_add := by intros; rfl

instance repMonoidalPreadditive : MonoidalPreadditive (Rep h n) :=
  monoidalPreadditive_of_faithful (braidedCenterEquivalence h n).inverse

instance repMonoidalLinear : MonoidalLinear k (Rep h n) :=
  MonoidalLinear.ofFaithful k (braidedCenterEquivalence h n).inverse

variable {h n}
local notation "μ" => moduleRepresentation h n
local notation "Z" => centerFunctor (h := h) (n := n)
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
variable (M N : Rep h n)

/-- Forget the tensor structure, retaining the given module over the opposite algebra. -/
abbrev asRightModule : RightModules h n := M

/-- The tensor module is computed by applying the explicit recovery functor to
the tensor of the two flux diagrams. -/
theorem tensor_obj :
    asRightModule (M ⊗ N) = recoveredModule n ((Z).obj M ⊗ (Z).obj N) := rfl

/-- The component (M ⊗ N)_g is the convolution ⨁_{ab=g} M_a ⊗ N_b. -/
def tensorFlux (g : G) : flux (μ (asRightModule (M ⊗ N))) g ≃ₗ[k]
    (fluxDiagram (μ M) ⊗ fluxDiagram (μ N)).obj ⟨g⟩ :=
  recoveredFlux n ((Z).obj M ⊗ (Z).obj N) g

/-- The vector represented by v_a ⊗ w_b in the g-flux of the tensor module, with ab=g. -/
def tensorVector {a b g : G} (p : a*b=g) (v : flux (μ M) a) (w : flux (μ N) b) :
    flux (μ (asRightModule (M ⊗ N))) g :=
  (tensorFlux M N g).symm (pureTensor (fluxDiagram (μ M)) (fluxDiagram (μ N)) p v w)

private theorem transport_rep {a c : G} (x : G) (p : a*x=x*c) (v : flux (μ M) a) :
    centralTransport ((Z).obj M) x p v = fluxTransport (μ M) x p v :=
  centralTransport_centerObject (X := ((Z).obj M).1) (fluxAction (μ M)) x p v

/-- The DPR coproduct on the source flux ab acts by
γ_x(a,b)(v_a E(a,x) ⊗ w_b E(b,x)). -/
theorem tensorVector_transport {a b c d : G} (x : G) (p : a*x=x*c) (q : b*x=x*d)
    (t : (a*b)*x=x*(c*d)) (v : flux (μ M) a) (w : flux (μ N) b) :
    fluxTransport (μ (asRightModule (M ⊗ N))) x t (tensorVector M N rfl v w) =
      ((conjugationCochain ω x a b : kˣ) : k) •
        tensorVector M N rfl (fluxTransport (μ M) x p v) (fluxTransport (μ N) x q w) := by
  apply (tensorFlux M N (c*d)).injective
  rw [map_smul]
  refine (recoveredFlux_transport n ((Z).obj M ⊗ (Z).obj N) x t _).trans ?_
  change centralTransport ((Z).obj M ⊗ (Z).obj N) x t
    (tensorFlux M N (a*b) (tensorVector M N rfl v w)) = _
  simp only [tensorVector,LinearEquiv.apply_symm_apply]
  have eq := centralTransport_tensor ((Z).obj M) ((Z).obj N) x p q t v w
  rw [transport_rep M x p v,transport_rep N x q w] at eq
  exact eq

/-- An arrow E(g,x) annihilates every vector of source degree a ≠ g. -/
theorem act_basis_of_ne {V : Type u} [AddCommGroup V] [Module k V]
    (s : RightRepresentation h n V) {a g : G} (ne : a ≠ g) (x : G) (v : flux s a) :
    (s (basis h n (g,x))).unop v.val = 0 := by
  have eq := congrArg (fun d => (s d).unop v.val) (projection_mul_basis h n a g x)
  have fixed : (s (basis h n (a,1))).unop v.val = v.val := v.property
  simpa only [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, fixed,ne,ite_false,
    map_zero,MulOpposite.unop_zero,LinearMap.zero_apply] using eq

/-- The action of every basis element ΔE(g,x) on a homogeneous tensor is zero
unless g=ab. In the surviving term the coproduct coefficient is γ_x(a,b). -/
theorem tensorVector_basis [DecidableEq G] {a b : G} (g x : G) (v : flux (μ M) a) (w : flux (μ N) b) :
    ((μ (asRightModule (M ⊗ N))) (basis h n (g,x))).unop (tensorVector M N rfl v w).val =
    if a*b=g then ((conjugationCochain ω x a b : kˣ) : k) •
      (tensorVector M N rfl (fluxTransport (μ M) x (ConjugationAction.target_eq a x) v)
        (fluxTransport (μ N) x (ConjugationAction.target_eq b x) w)).val else 0 := by
  split
  · subst g
    have t : (a*b)*x=x*(rightConjugation x a * rightConjugation x b) := by
      rw [← map_mul]
      exact ConjugationAction.target_eq _ _
    rw [← fluxTransport_apply _ x t, tensorVector_transport M N x
      (ConjugationAction.target_eq a x) (ConjugationAction.target_eq b x)]
    rfl
  · exact act_basis_of_ne _ (by assumption) _ _

variable (n) in
/-- In degree g the map of a recovered module is the original graded map f_g. -/
theorem recoveredFlux_map {S T : Center (TwistedGradedVec ω h)} (f : S ⟶ T) (g : G)
    (v : flux (μ (recoveredModule n S)) g) :
    recoveredFlux n T g (mapFlux ((centerEquivalence (h := h) (n := n)).inverse.map f) g v) =
      f.f.hom.app ⟨g⟩ (recoveredFlux n S g v) := by
  have e := (centerEquivalence (h := h) (n := n)).counitIso.hom.naturality f
  exact congrArg (fun m => m.f.hom.app ⟨g⟩ v) e

/-- In the right-module convention the braiding sends v_a ⊗ w_b to w_b ⊗ v_a U_b.
This is the flip after the action of R₂₁ = ∑_b U_b ⊗ p_b. -/
theorem braiding_tensorVector {a b c : G} (p : a*b=b*c)
    (v : flux (μ M) a) (w : flux (μ N) b) :
    mapFlux (h := h) (n := n) (β_ M N).hom (a*b) (tensorVector M N rfl v w) =
      tensorVector N M p.symm w (fluxTransport (μ M) b p v) := by
  apply (tensorFlux N M (a*b)).injective
  refine (recoveredFlux_map n (β_ ((Z).obj M) ((Z).obj N)).hom (a*b) _).trans ?_
  change ((fluxAction (μ M)).crossing (fluxDiagram (μ N))).app ⟨a*b⟩
    (tensorFlux M N (a*b) (tensorVector M N rfl v w)) = _
  simp only [tensorVector,LinearEquiv.apply_symm_apply]
  exact ConjugationAction.crossing_pure (fluxAction (μ M)) (fluxDiagram (μ N)) p rfl v w

/-- The equivalence preserves the two braidings, in both directions. -/
theorem exists_braidedCenterEquivalence (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω) :
    ∃ e : Center (TwistedGradedVec ω h) ≌ Rep h n, e.functor.Linear k ∧ Nonempty e.functor.Braided ∧
      Nonempty e.inverse.Braided :=
  ⟨braidedCenterEquivalence h n, inferInstance, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

end CatLib.TwistedDouble
