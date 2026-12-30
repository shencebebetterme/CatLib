/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:22:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OneResidue

/-! # Frobenius on a single residue

If the class of z has eigenvalue l, inverse Frobenius multiplies
the scalar residue by ql. The graph of this functional on the image
of the projection is stable. This gives an eigenclass on that image.
Only classes satisfying the specified unramified conditions have to
form a finite-dimensional space.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 195000

variable {A B V K : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {j : B →* A} {ρ : Representation ℂ A V} {D : Set B} {q : ℕ} {a : A} {t : B}
  {l : ℂ}

/-- Eigenvalue on a subspace carrying a nonzero eigenfunctional. -/
theorem residue_eigenvector {R : Submodule ℂ (V × ℂ)} {S : Submodule ℂ V}
    [FiniteDimensional ℂ S] {T : End ℂ V}
    (mem : ∀ x c, (x,c) ∈ R → x ∈ S)
    (zero : ∀ c, (0,c) ∈ R → c = 0) (one : ∃ x, (x,1) ∈ R)
    (stable : ∀ x c, (x,c) ∈ R → (T x,l*c) ∈ R) :
    ∃ x ∈ S, End.HasEigenvector T l x := by
  let U := R.map (fst ℂ V ℂ)
  have us : U ≤ S := by
    rintro _ ⟨⟨x,c⟩,h,rfl⟩
    exact mem x c h
  have := Submodule.finiteDimensional_of_le us
  have un (x) (hx : x ∈ U) : T x ∈ U := by
    obtain ⟨⟨u,c⟩,h,rfl⟩ := hx
    exact ⟨_,stable u c h,rfl⟩
  let F : End ℂ U := T.restrict un - l • LinearMap.id
  by_contra! h
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    have e : T x.val - l • x.val = 0 := congrArg Subtype.val hx
    by_contra bad
    exact h x (us x.2) ⟨End.mem_eigenspace_iff.mpr (sub_eq_zero.mp e),
      fun eq => bad (Subtype.ext eq)⟩
  obtain ⟨x,hx⟩ := one
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp inj ⟨x,⟨_,hx,rfl⟩⟩
  have ey : T y.val - l • y.val = x := congrArg Subtype.val hy
  obtain ⟨⟨v,c⟩,hv,e⟩ := y.property
  change v = y.val at e
  subst v
  have u := R.sub_mem (stable _ _ hv) (R.smul_mem l hv)
  have m : (x,0) ∈ R := by
    simpa only [Prod.smul_mk,Prod.mk_sub_mk,ey,smul_eq_mul,sub_self] using u
  exact one_ne_zero (zero 1 (by simpa using R.sub_mem hx m))

namespace InvariantForm
variable {α : Representation ℂ B V} (Q : InvariantForm α)
  {z w : adicCocycles κ α} {b : B → ℂ}

omit [CompactSpace B] in
theorem of_primitive (h : Q.Primitive z w b) (hb : PlaceContinuous κ b) :
    ∃ y : adicCocycles κ (Q.extension z), Q.project y = w ∧ ∀ g, eval g y = (eval g w,b g) := by
  have a := ((adicCocycles.continuous w).map (inl ℂ V ℂ)).add (hb.map (inr ℂ V ℂ))
  refine ⟨⟨⟨fun g => (eval g w,b g),(groupCohomology.mem_cocycles₁_iff _).mpr ?_⟩,?_⟩,
    adicCocycles.ext fun _ => rfl,fun _ => rfl⟩
  · intro g x
    change (eval (g*x) w,b (g*x)) = (α g (eval x w) + eval g w,
      b x + Q.form (eval g z) (α g (eval x w)) + b g)
    rw [law,h,add_assoc (b g),add_comm (b g)]
  simpa only [inl_apply,inr_apply,Prod.mk_add_mk,add_zero,zero_add] using! a

omit [CompactSpace B] in
theorem primitive_change (h : Q.Primitive z w b) {z' : adicCocycles κ α} {v : V}
    (e : ∀ g, eval g z' = l • eval g z + (α g v - v)) :
    Q.Primitive z' w (fun g => l * b g - Q.form v (eval g w)) := by
  intro g x
  dsimp only
  rw [h,law,e]
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,Q.invariant]
  ring

end InvariantForm

namespace NormalInclusion

variable (N : NormalInclusion j) (P : InvariantForm ρ)

local notation "β" => pull ρ j
local notation "Q" => P.pullForm j
local notation "Z" => CoefficientAction.z1 κ (N.coefficients ρ)

variable (z : adicCocycles κ (pull ρ j))

theorem stable_residue (c : PlaceContinuous κ ρ)
    (st : ∀ g ∈ D, N.action a g ∈ D)
    (scale : ∀ y ∈ vanishing κ ((Q).extension (κ := κ) z) D,
      eval (N.action a t) y = (q : ℂ) • eval t y)
    (hz : (N.coefficients ρ).h1 (κ := κ) (c.comp N.continuous) a (mkClass κ β z) =
      l • mkClass κ β z)
    {x : adicH1 κ β} {r : ℂ} (h : (x,r) ∈ (Q).residueGraph (κ := κ) z D t) :
    ((N.coefficients ρ).h1 (κ := κ) (c.comp N.continuous) a⁻¹ x, q*l*r) ∈
      (Q).residueGraph (κ := κ) z D t := by
  obtain ⟨y,hy,ey,u⟩ := h
  change mkClass κ β ((Q).project y) = x at ey
  change eval t y = (0,r) at u
  rw [CoefficientAction.h1_class,← map_smul] at hz
  obtain ⟨v,hv⟩ := representatives (α := β) (κ := κ) (z := Z a z) (w := l • z) hz
  have prim := (Q).primitive_change ((Q).primitive y) (l := l) (z' := Z a z)
    (v := v) fun g => by rw [hv,map_smul]
  let b := fun g => l * (eval g y).2 - P.form v (eval g y).1
  have ct : PlaceContinuous κ b :=
    (((adicCocycles.continuous y).map (snd ℂ V ℂ)).map (l • (LinearMap.id : End ℂ ℂ))).sub
      (((adicCocycles.continuous y).map (fst ℂ V ℂ)).map (P.form v))
  have cp : (Q).Primitive (Z a z) ((Q).project y) b := by
    simpa only [b,InvariantForm.project_eval] using! prim
  have el := P.transport_primitive (a := a) (κ := κ) N (z := z) (y := (Q).project y) (b := b) cp
  have cpair : Continuous (fun g : B => (a,g)) := continuous_const.prodMk continuous_id
  have co := N.continuous_action.comp cpair
  have lift := (Q).of_primitive (κ := κ) (z := z) (w := Z a⁻¹ ((Q).project y))
    (b := fun g => b (N.action a g)) el (ct.comp (p := fun g => N.action a g) co)
  obtain ⟨w,e,hw⟩ := lift
  have value (g : B) : eval g w = (ρ a⁻¹ (eval (N.action a g) y).1,b (N.action a g)) := by
    rw [hw,CoefficientAction.z1_apply,inv_inv]
    rfl
  refine ⟨w,fun g m => ?_,?_,?_⟩
  · rw [value]
    simp [b,hy _ (st g m)]
  · dsimp only
    rw [e,← ey,CoefficientAction.h1_class]
  rw [value]
  simp [b,scale y hy,u,mul_left_comm,mul_assoc]

theorem reciprocal_of_residue [FiniteDimensional ℂ V]
    (c : PlaceContinuous κ ρ)
    (triv : ∀ g ∈ insert t D, (Q).extension (κ := κ) z g = 1)
    (st : ∀ g ∈ D, N.action a g ∈ D)
    (scale : ∀ y ∈ vanishing κ ((Q).extension (κ := κ) z) D,
      eval (N.action a t) y = (q : ℂ) • eval t y)
    (rel : ScalarRelation κ D t) (span : ResidueSpan κ ((Q).extension (κ := κ) z) D t)
    (hz : End.HasEigenvector ((N.coefficients ρ).h1 (κ := κ) (c.comp N.continuous) a)
      l (mkClass κ β z))
    [FiniteDimensional ℂ (vanishingClasses κ β D)] :
    ∃ x ∈ vanishingClasses κ β D, End.HasEigenvector
      ((N.coefficients ρ).h1 (κ := κ) (c.comp N.continuous) a⁻¹) (q*l) x := by
  obtain ⟨y,m,r⟩ := (Q).unit_residue z hz.2 span
  refine residue_eigenvector (R := (Q).residueGraph (κ := κ) z D t)
    (fun _ _ h => (Q).residue_mem z h)
    (fun _ h => (Q).residue_zero z rel (c.comp N.continuous) triv h)
    ⟨_,y,m,rfl,r⟩ (fun _ _ h => ?_)
  exact N.stable_residue P z c st scale (End.mem_eigenspace_iff.mp hz.1) h

end NormalInclusion

end CatLib.Frobenius.External.Companion
