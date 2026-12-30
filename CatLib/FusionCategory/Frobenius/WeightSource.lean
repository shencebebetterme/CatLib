/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:02:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UnramifiedQuotient
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Passing a weight bound to a subquotient

The full space of Galois cocycles allows ramification at arbitrarily
many places. Keep a finite-dimensional source of classes with an
upper bound, and pass the bound through any equivariant map.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] {T : End ℂ V} {S : End ℂ W} {L : Submodule ℂ V}
  {M : Submodule ℂ W} {q : ℕ}

theorem eigenvalue_of_image [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] W)
    (h : ∀ v, S (f v) = f (T v)) {w : W} {l : ℂ} (ev : S.HasEigenvector l w)
    (m : w ∈ LinearMap.range f) : T.HasEigenvalue l := by
  obtain ⟨v,rfl⟩ := m
  by_contra ne
  have inj : Function.Injective (T - l • (1 : End ℂ V)) := by
    rw [← LinearMap.ker_eq_bot,← End.eigenspace_def]
    exact not_ne_iff.mp (mt End.hasEigenvalue_iff.mpr ne)
  let u := T - l • (1 : End ℂ V)
  have eq (x) : f (u x) = S (f x) - l • f x := by
    simp [u,h]
  have st : ∀ x ∈ LinearMap.ker f, u x ∈ LinearMap.ker f := by
    intro x m
    rw [LinearMap.mem_ker,eq,LinearMap.mem_ker.mp m,map_zero,smul_zero,sub_zero]
  have e : u v ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker,eq,ev.apply_eq_smul,sub_self]
  have i : Function.Injective (u.restrict st) :=
    fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective.mp i) ⟨_,e⟩
  have same : a.val = v := inj (congrArg Subtype.val ha)
  exact ev.2 (same ▸ (show f a.val = 0 from a.property))

theorem eigenvalue_of_power [FiniteDimensional ℂ V] {l : ℂ} {m : ℕ}
    (ev : (T^m).HasEigenvalue l) : ∃ u, T.HasEigenvalue u ∧ u^m = l := by
  let E := (T^m).eigenspace l
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr (End.hasEigenvalue_iff.mp ev)
  have st : ∀ v ∈ E, T v ∈ E := by
    intro v hv
    apply End.mem_eigenspace_iff.mpr
    rw [← End.mul_apply,← pow_succ,pow_succ',End.mul_apply,End.mem_eigenspace_iff.mp hv,map_smul]
  obtain ⟨u,e⟩ := End.exists_eigenvalue (T.restrict st)
  obtain ⟨v,hv⟩ := e.exists_hasEigenvector
  have w : T.HasEigenvector u v.val :=
    ⟨End.mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul),
      fun h => hv.2 (Subtype.ext h)⟩
  refine ⟨u,End.hasEigenvalue_of_hasEigenvector w,?_⟩
  exact smul_left_injective ℂ w.2 ((w.pow_apply m).symm.trans (End.mem_eigenspace_iff.mp v.property))

/-- All classes of interest lift equivariantly from one finite space. -/
def WeightSource (q : ℕ) (T : End ℂ V) (L : Submodule ℂ V) : Prop :=
  ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X) (_ : FiniteDimensional ℂ X)
    (F : End ℂ X) (f : X →ₗ[ℂ] V), (∀ u, F.HasEigenvalue u → (q : ℝ) * ‖u‖^2 ≤ 1) ∧
    (∀ x, T (f x) = f (F x)) ∧ L ≤ LinearMap.range f

theorem WeightSource.bound (h : WeightSource q T L) {l : ℂ} {v : V} (m : v ∈ L)
    (ev : T.HasEigenvector l v) : (q : ℝ) * ‖l‖^2 ≤ 1 := by
  obtain ⟨X,_,_,_,F,f,a,c,d⟩ := h
  exact a _ (eigenvalue_of_image f c ev (d m))

theorem WeightSource.map (h : WeightSource q T L) (f : V →ₗ[ℂ] W) (m : ℕ)
    (eq : ∀ v, S (f v) = f ((T^m) v)) (le : M ≤ L.map f) :
    WeightSource (q^m) S M := by
  obtain ⟨X,_,_,_,F,g,a,c,d⟩ := h
  refine ⟨X,_,_,inferInstance,F^m,f.comp g,?_,?_,?_⟩
  · intro l e
    obtain ⟨u,k,rfl⟩ := eigenvalue_of_power e
    rw [Nat.cast_pow,norm_pow,← pow_mul,mul_comm m,pow_mul,← mul_pow]
    exact pow_le_one₀ (by positivity) (a _ k)
  · intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,eq]
    apply congrArg f
    clear eq le
    induction m with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ' F,End.mul_apply,End.mul_apply,ih,c]
  intro w mw
  obtain ⟨v,mv,rfl⟩ := le mw
  obtain ⟨x,rfl⟩ := d mv
  exact ⟨x,rfl⟩

variable {B A Q U : Type} [Group B] [TopologicalSpace B] [CompactSpace B]
  [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group Q] [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
  [Group U] [TopologicalSpace U] [T2Space U] [IsTopologicalGroup U]
  {j : B →* A} {k : Q →* U} {s : B →* Q} {t : A →* U}
  {p ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {D : Set B} {ρ : Representation ℂ U V}

omit [CompactSpace Q] in
theorem CoefficientMap.lift_class {α : Representation ℂ B V} {β : Representation ℂ Q V}
    (g : CoefficientMap s β α) (e : g.linear = LinearMap.id) (eq : α = pull β s)
    (sur : Function.Surjective s) (hp : ℓ.Coprime p) (h : TameKernel p s D) :
    vanishingClasses κ.toRingHom α D ≤ LinearMap.range (g.first κ.toRingHom) := by
  subst α
  rintro _ ⟨z,m,rfl⟩
  obtain ⟨y,v⟩ := descend s g.cont sur z (h.vanish hp z m)
  refine ⟨mkClass κ.toRingHom β y,?_⟩
  rw [g.first_class]
  apply congrArg (mkClass _ _)
  apply adicCocycles.ext
  intro b
  rw [g.eval_cocycle,e,v,LinearMap.id_apply]

theorem FrobeniusMap.weightSource (F : FrobeniusMap j k s t)
    (c : PlaceContinuous κ.toRingHom ρ) (a : A)
    (hp : ℓ.Coprime p) (h : TameKernel p s D)
    [FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ k))]
    (bound : ∀ z ∈ F.target.firstRoots c (t a), (q : ℝ) * ‖z‖ ^ 2 ≤ 1) :
    WeightSource q ((F.source.coefficients (pull ρ t)).h1 (κ := κ.toRingHom)
      ((F.cont c).comp F.source.continuous) a)
      (vanishingClasses κ.toRingHom (pull (pull ρ t) j) D) := by
  let f := F.restriction ρ
  let W := (F.target.coefficients ρ).h1 (κ := κ.toRingHom)
    (c.comp F.target.continuous) (t a)
  refine ⟨_,_,_,inferInstance,W,f.first κ.toRingHom,?_,?_,
    f.lift_class rfl (F.agrees ρ) F.surj hp h⟩
  · exact fun z m => bound z ((Polynomial.mem_roots W.charpoly_monic.ne_zero).mpr
      ((End.hasEigenvalue_iff_isRoot_charpoly W z).mp m))
  exact f.natural ((F.cont c).comp F.source.continuous) (c.comp F.target.continuous)
    (F.source.coefficients (pull ρ t)) (F.target.coefficients ρ) a (t a)
    (fun _ => rfl) (fun b => by rw [NormalInclusion.coefficients_act,F.action,map_inv]; rfl)

end CatLib.Frobenius.External.Companion
