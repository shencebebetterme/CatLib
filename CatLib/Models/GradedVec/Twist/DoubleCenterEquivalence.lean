/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:17:10 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleCenterFunctor
public import CatLib.Models.GradedVec.Twist.ConjugationReconstruction
public import CatLib.Models.GradedVec.Twist.ConjugationRepresentation
public import CatLib.Models.GradedVec.Twist.FluxDecomposition
public import CatLib.CategoryTheory.ChosenPreimages

/-! # Recovering a right module from a central graded space

For Z = (V, β), the homogeneous crossings give a Dᵒᵖ-module on ∏_a V_a.
Evaluation of its g-flux at g identifies that flux with the original V_g.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open CategoryTheory GradedVec TwistedGradedVec MulOpposite
open scoped Classical
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} (n : IsNormalizedAssociator ω)
  (Z : Center (TwistedGradedVec ω h))
local notation "r" => conjugationAction Z
local notation "ρ" => ConjugationAction.totalRepresentation (conjugationAction Z) h n
local notation "V" => ObjectProperty.FullSubcategory.obj (Sigma.fst Z)

/-- Recover the finite right module with E(a,x) acting by the transport extracted from β. -/
def recoveredModule : RightModules h n := rightModuleOf h n ρ

local notation "R" => moduleRepresentation h n (recoveredModule n Z)

/-- The recovered projection p_a retains exactly the coordinate v_a. -/
theorem projection_total (a : G) (v : underlying h n (recoveredModule n Z)) :
    (R (basis h n (a,1))).unop v = Pi.single a (v a) := by
  change (ρ (basis h n (a,1))).unop _ = _
  rw [ConjugationAction.totalRepresentation_basis]
  let p : a*1=1*a := by simp
  exact (ConjugationAction.arrow_apply r 1 p v).trans
    (congrArg (Pi.single a) (ConjugationAction.transport_one r n a (v a)))

/-- Evaluation at a identifies the recovered flux of degree a with V_a. Its inverse
is the single-coordinate inclusion v ↦ ι_a v. -/
def recoveredFlux (a : G) : flux R a ≃ₗ[k] (V).obj ⟨a⟩ := by
  let e := rightModuleOfEquiv h n ρ
  let f : flux R a →ₗ[k] (V).obj ⟨a⟩ := (LinearMap.proj a) ∘ₗ e.toLinearMap ∘ₗ (flux R a).subtype
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro v w eq
    apply Subtype.ext
    have fixed (u : flux R a) : Pi.single a (u.val a) = u.val :=
      (projection_total n Z a u.val).symm.trans u.property
    exact (fixed v).symm.trans ((congrArg (Pi.single a) eq).trans (fixed w))
  · intro v
    let w : underlying h n (recoveredModule n Z) := Pi.single a v
    have mem : w ∈ flux R a := by
      change (R (basis h n (a,1))).unop w = w
      rw [projection_total]
      simp [w]
      rfl
    exact ⟨⟨w,mem⟩, Pi.single_eq_same ..⟩

/-- The evaluation isomorphism intertwines flux transport with the original action r_x. -/
theorem recoveredFlux_transport {a b : G} (x : G) (p : a*x=x*b) (v : flux R a) :
    recoveredFlux n Z b (fluxTransport R x p v) = centralTransport Z x p (recoveredFlux n Z a v) := by
  change (fluxTransport R x p v).val b = centralTransport Z x p (v.val a)
  rw [fluxTransport_apply]
  change ((ρ (basis h n (a,x))).unop _ : ∀ g : G, (V).obj ⟨g⟩) b = _
  rw [ConjugationAction.totalRepresentation_basis]
  exact (congrFun (ConjugationAction.arrow_apply r x p v.val) b).trans (Pi.single_eq_same ..)

/-- Applying the center functor to the recovered module yields a central object
isomorphic to Z via (v_g)_g ↦ v_g in flux g. -/
def recoveryIso : (centerFunctor (h := h) (n := n)).obj (recoveredModule n Z) ≅ Z := by
  let e : (representationCenter R).1 ≅ Z.1 := ObjectProperty.isoMk _ (Discrete.natIso
    (fun ⟨a⟩ => (recoveredFlux n Z a).toModuleIso))
  let f : representationCenter R ⟶ Z := homOfTransport e.hom (by
    intro a b x p v
    change recoveredFlux n Z b (centralTransport (representationCenter R) x p v) = _
    have eq := centralTransport_centerObject (X := (representationCenter R).1) (fluxAction R) x p v
    exact (congrArg (recoveredFlux n Z b) eq).trans (recoveredFlux_transport n Z x p v))
  exact @Center.isoMk _ _ _ _ _ f (inferInstanceAs (IsIso e.hom))

instance centerFunctor_essSurj : (centerFunctor (h := h) (n := n)).EssSurj where
  mem_essImage Z := ⟨recoveredModule n Z, ⟨recoveryIso n Z⟩⟩

section Fullness
variable {n} {M N : RightModules h n}
local notation "μ" => moduleRepresentation h n
local notation "D" => Algebra h n
variable (f : (centerFunctor (h := h) (n := n)).obj M ⟶
  (centerFunctor (h := h) (n := n)).obj N)

/-- The components of a morphism in the center give k-linear maps M p_a → N p_a. -/
abbrev component (a : G) : flux (μ M) a →ₗ[k] flux (μ N) a := (f.f.hom.app ⟨a⟩).hom

private theorem component_transport {a b : G} (x : G) (p : a*x=x*b) (v : flux (μ M) a) :
    component f b (fluxTransport (μ M) x p v) = fluxTransport (μ N) x p (component f a v) := by
  have em := centralTransport_centerObject (X := (representationCenter (μ M)).1) (fluxAction (μ M)) x p v
  have en := centralTransport_centerObject (X := (representationCenter (μ N)).1) (fluxAction (μ N)) x p (component f a v)
  exact (congrArg (component f b) em.symm).trans ((map_centralTransport f x p v).trans en)

/-- Reassemble the graded components of f into a map on the underlying vector spaces. -/
def assemble : underlying h n M →ₗ[k] underlying h n N :=
  (fluxDecomposition (μ N)).symm.toLinearMap ∘ₗ LinearMap.piMap (component f) ∘ₗ
    (fluxDecomposition (μ M)).toLinearMap

theorem assemble_flux (v : underlying h n M) :
    fluxDecomposition (μ N) (assemble f v) = fun a => component f a (fluxDecomposition (μ M) v a) :=
  (fluxDecomposition (μ N)).apply_symm_apply _

private theorem assemble_basis (a x : G) (v : underlying h n M) :
    assemble f (((μ M) (basis h n (a,x))).unop v) =
      ((μ N) (basis h n (a,x))).unop (assemble f v) := by
  apply (fluxDecomposition (μ N)).injective
  let b := rightConjugation x a
  let p : a*x=x*b := ConjugationAction.target_eq a x
  rw [assemble_flux,fluxDecomposition_basis (μ M) x p,fluxDecomposition_basis (μ N) x p,assemble_flux]
  funext c
  by_cases e : c=b
  · subst c
    simpa only [Pi.single_eq_same] using component_transport f x p (fluxDecomposition (μ M) v a)
  · simp [Pi.single_eq_of_ne e]

private theorem assemble_act (d : D) (v : underlying h n M) :
    assemble f (((μ M) d).unop v) = ((μ N) d).unop (assemble f v) := by
  rw [← (basis h n).sum_repr d]
  simp only [map_sum,Finset.unop_sum,LinearMap.sum_apply,map_smul,unop_smul,LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  rintro ⟨a,x⟩ _
  rw [assemble_basis]

/-- The inverse on morphisms sends a central map to its unique D-linear extension. -/
def preimageCenter : M ⟶ N := ObjectProperty.homMk (ModuleCat.ofHom {
  toFun := assemble f
  map_add' := (assemble f).map_add
  map_smul' := fun d v => by exact assemble_act f d.unop v })

instance centerFunctor_full : (centerFunctor (h := h) (n := n)).Full where
  map_surjective {M N} f := by
    refine ⟨preimageCenter f, Center.ext _ _ (ObjectProperty.hom_ext _ ?_)⟩
    apply NatTrans.ext
    funext ⟨a⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change mapFlux (preimageCenter f) a v = component f a v
    apply Subtype.ext
    have projected := congrFun (assemble_flux f v.val) a
    have fixed : (fluxDecomposition (μ M) v.val a) = v := Subtype.ext v.property
    rw [fixed] at projected
    exact (mapFlux (preimageCenter f) a v).property.symm.trans (congrArg Subtype.val projected)

/-- As categories, right D^ω(G)-modules and central objects of Vec_G^ω are equivalent. -/
def centerEquivalence : RightModules h n ≌ Center (TwistedGradedVec ω h) :=
  equivalenceOfLifts (centerFunctor (h := h) (n := n)) (.ofFullyFaithful _)
    (recoveredModule n) (recoveryIso n)

end Fullness

end CatLib.TwistedDouble
