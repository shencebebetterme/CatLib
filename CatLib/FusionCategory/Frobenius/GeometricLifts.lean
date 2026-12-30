/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:54:35 +08:00
-/
module

public import Mathlib.RingTheory.Invariant.Profinite
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Lifting geometric points through a normal extension

To control maps to a field instead of just prime ideals, adjoin a
variable for every element of the upper ring. Give these variables
the same values in the two maps. The equations Xₛ = s then turn
conjugacy of the two kernels into conjugacy of the maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open MvPolynomial
open scoped Pointwise

variable {R S G F : Type} [CommRing R] [CommRing S] [Field F]

theorem extend_to_integral [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    [IsAlgClosed F] (inj : Function.Injective (algebraMap R S)) (f : R →+* F) :
    ∃ g : S →+* F, ∀ r, g (algebraMap R S r) = f r := by
  have k : RingHom.ker (algebraMap R S) ≤ RingHom.ker f := by
    intro x hx
    exact RingHom.mem_ker.mpr (by rw [inj ((RingHom.mem_ker.mp hx).trans (map_zero _).symm),
      map_zero])
  have := RingHom.ker_isPrime f
  obtain ⟨Q,hq,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ k
  have lies : Q.LiesOver (RingHom.ker f) := ⟨e.symm⟩
  let := f.kerLift.toAlgebra
  have : Module.IsTorsionFree (R ⧸ RingHom.ker f) F :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr f.kerLift_injective
  let g : (S ⧸ Q) →ₐ[R ⧸ RingHom.ker f] F := IsAlgClosed.lift
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q),fun r => ?_⟩
  exact (g.commutes (Ideal.Quotient.mk _ r)).trans (f.kerLift_mk r)

variable [Group G] [MulSemiringAction G S]

@[instance_reducible] private def coefficientsAction (G S : Type) [Group G] [CommRing S] [MulSemiringAction G S] :
    MulSemiringAction G (MvPolynomial S S) where
  smul g := map (MulSemiringAction.toRingHom G S g)
  one_smul p := by
    ext d
    exact (coeff_map (MulSemiringAction.toRingHom G S 1) p d).trans (one_smul G _)
  mul_smul g h p := by
    ext d
    change (map (MulSemiringAction.toRingHom G S (g*h)) p).coeff d =
      (map (MulSemiringAction.toRingHom G S g) (map (MulSemiringAction.toRingHom G S h) p)).coeff d
    rw [coeff_map,coeff_map,coeff_map]
    exact mul_smul g h _
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

variable [TopologicalSpace G]

private theorem on_polynomials (c : ∀ s : S, IsLocallyConstant fun g : G => g • s)
    (p : MvPolynomial S S) :
    IsLocallyConstant fun g : G => map (MulSemiringAction.toRingHom G S g) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C]
    exact (c a).comp C
  | add p q ih jh =>
    simp only [map_add]
    exact ih.add jh
  | mul_X p i ih =>
    simp only [map_mul,map_X]
    exact ih.comp (· * X i)

/-- A single group element matches the two geometric points. -/
theorem conjugate_lifts [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
    (c : ∀ s : S, IsLocallyConstant fun g : G => g • s)
    (f h : S →+* F) (agree : ∀ s, (∀ g : G, g • s = s) → f s = h s) :
    ∃ g : G, ∀ s, h (g • s) = f s := by
  let P := MvPolynomial S S
  let : MulSemiringAction G P := coefficientsAction G S
  let : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  have : ContinuousSMul G P :=
    ⟨continuous_prod_of_discrete_right.mpr fun p => (on_polynomials c p).continuous⟩
  let A := FixedPoints.subring P G
  have : Algebra.IsInvariant A P G := ⟨fun x hx => ⟨⟨x,hx⟩,rfl⟩⟩
  let u : P →+* F := eval₂Hom f f
  let v : P →+* F := eval₂Hom h f
  have eq (p : A) : u p.val = v p.val := by
    change eval₂ f f p.val = eval₂ h f p.val
    rw [eval₂_eq_eval_map,eval₂_eq_eval_map]
    apply congrArg (eval f)
    ext d
    rw [coeff_map,coeff_map]
    apply agree
    intro g
    have e : map (MulSemiringAction.toRingHom G S g) p.val = p.val := p.property g
    exact (coeff_map (MulSemiringAction.toRingHom G S g) p.val d).symm.trans
      (congrArg (fun p : P => p.coeff d) e)
  have under : (RingHom.ker u).under A = (RingHom.ker v).under A := by
    ext p
    change u p.val = 0 ↔ v p.val = 0
    rw [eq]
  have := RingHom.ker_isPrime u
  have := RingHom.ker_isPrime v
  obtain ⟨g,e⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := G) (RingHom.ker u) (RingHom.ker v) under
  refine ⟨g,fun s => ?_⟩
  have rel : C s - X s ∈ RingHom.ker u := by
    rw [RingHom.mem_ker]
    change eval₂Hom f f (C s - X s : MvPolynomial S S) = 0
    rw [map_sub,eval₂Hom_C,eval₂Hom_X',sub_self]
  have w := Ideal.smul_mem_pointwise_smul g _ _ rel
  rw [← e,RingHom.mem_ker] at w
  change eval₂Hom h f (map (MulSemiringAction.toRingHom G S g) (C s - X s)) = 0 at w
  simpa only [map_sub,map_C,map_X,eval₂Hom_C,eval₂Hom_X',sub_eq_zero] using! w

end CatLib.Frobenius.External.Companion.Affine
