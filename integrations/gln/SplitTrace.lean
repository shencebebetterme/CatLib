/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 12:54:13 +08:00
-/
import integrations.gln.FiniteCocycles

/-! # Removing the coboundary contribution from every Frobenius trace -/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix PadicSections PadicSections.G FunctionFieldLanglands
open ProductFormulaTraceTheory UniversalCocycleFamily GaussianElimination
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section
open LinearMap
variable {K U V W : Type} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K W]

theorem split_trace (f : V →ₗ[K] U) (g : U →ₗ[K] V)
    (a : W →ₗ[K] V) (b : V →ₗ[K] W) (T : V →ₗ[K] V) (S : W →ₗ[K] W)
    (fa : ∀ x, f (a x) = 0) (gf : ∀ x, g (f x) = x - a (b x))
    (ba : ∀ x, b (a x) = x) (ta : ∀ x, T (a x) = a (S x)) (n : ℕ) (hn : 1 ≤ n) :
    LinearMap.trace K U ((f ∘ₗ T ∘ₗ g)^n) =
      LinearMap.trace K V (T^n) - LinearMap.trace K W (S^n) := by
  have e : (f ∘ₗ T ∘ₗ g)^n = f ∘ₗ (T^n) ∘ₗ g := by
    induction n,hn using Nat.le_induction with
    | base => rw [pow_one,pow_one]
    | succ n hn ih =>
      rw [pow_succ',ih,pow_succ']
      ext x
      simp only [Module.End.mul_apply,LinearMap.comp_apply,gf,map_sub,ta,fa,sub_zero]
  have t : ∀ x, (T^n) (a x) = a ((S^n) x) := by
    clear e hn
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,ta]
  have p : ((T^n) ∘ₗ g) ∘ₗ f = T^n - (a ∘ₗ (S^n)) ∘ₗ b := by
    ext x; simp only [LinearMap.comp_apply,gf,map_sub,t,LinearMap.sub_apply]
  have q : b ∘ₗ (a ∘ₗ (S^n)) = S^n := by ext x; simp only [LinearMap.comp_apply,ba]
  rw [e,LinearMap.trace_comp_comm',p,map_sub,LinearMap.trace_comp_comm' b,q]

end

open LinearMap
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {J d : Type} [Fintype J] [DecidableEq J] [Fintype d] [DecidableEq d]
    {I : Set Γ} {O Λ : Type} [CommRing O] [Algebra O (PadicAlgCl l)]
    [Ring Λ] [Algebra O Λ] {κ : Γ →* Λ} {ξ : J → Γ → Λ} {y : J → Γ}

def reducedOperator (κ : Γ →* Λ) (ξ : J → Γ → Λ) (y : J → Γ)
    (w : Γ) (u : Λ) (φ : Γ →* Γ) (B : Λ) : Matrix J J Λ :=
  Matrix.of fun i j => B * ξ j (φ (y i)) - (1 - κ (y i)) * (u * (B * ξ j (φ w)))

theorem reduced_trace (h : UniversalCocycleFamily.Fam l O κ I ξ y)
    (lc : IsLocallyConstant κ) (hi : ∀ g ∈ I, κ g = 1)
    (w : Γ) (u : Λ) (hu : u * (1 - κ w) = 1)
    (φ : Γ →* Γ) (hc : Continuous φ) (hI : ∀ g ∈ I, φ g ∈ I)
    (B : Λ) (hB : ∀ g, B * κ (φ g) = κ g * B)
    (ρ : Λ →ₐ[O] Matrix d d (PadicAlgCl l))
    [FiniteDimensional (PadicAlgCl l) (CocyclesVanishingOn (fun g => ρ (κ g)) I)]
    (n : ℕ) (hn : 1 ≤ n)
    (T : Module.End (PadicAlgCl l) (CocyclesVanishingOn (fun g => ρ (κ g)) I))
    (ht : ∀ z g, (T z).1 g = ρ B ^ n *ᵥ z.1 (φ^[n] g)) :
    ((bm ρ.toRingHom (reducedOperator κ ξ y w u φ B)) ^ n).trace =
      LinearMap.trace _ _ T - (ρ B ^ n).trace := by
  let Z := CocyclesVanishingOn (fun g => ρ (κ g)) I
  let a : (d → PadicAlgCl l) →ₗ[PadicAlgCl l] Z :=
    { toFun := fun v => ⟨fun g => ρ (1 - κ g) *ᵥ v,
        (lc.comp fun b => ρ (1 - b) *ᵥ v).continuous,
        fun g hg => by simp [hi g hg],
        fun g k => by simp [sub_mulVec,mulVec_sub]⟩
      map_add' := fun v v' => Subtype.ext (funext fun g => mulVec_add _ _ _)
      map_smul' := fun c v => Subtype.ext (funext fun g => mulVec_smul _ _ _) }
  let b : Z →ₗ[PadicAlgCl l] (d → PadicAlgCl l) :=
    { toFun := fun z => ρ u *ᵥ z.val w
      map_add' := fun _ _ => mulVec_add _ _ _
      map_smul' := fun c z => mulVec_smul (ρ u) c (z.val w) }
  have ba : ∀ v, b (a v) = v := by
    intro v
    change ρ u *ᵥ ρ (1 - κ w) *ᵥ v = v
    rw [mulVec_mulVec,← map_mul,hu,map_one,one_mulVec]
  let read : Z →ₗ[PadicAlgCl l] (J × d → PadicAlgCl l) :=
    { toFun := fun z x => z.val (y x.1) x.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f := read.comp (LinearMap.id - a.comp b)
  let g : (J × d → PadicAlgCl l) →ₗ[PadicAlgCl l] Z :=
    { toFun := fun v => ⟨_,Submodule.sum_mem Z fun j (_ : j ∈ Finset.univ) =>
        (h d ρ).1 j fun i => v (j,i)⟩
      map_add' := fun v v' => by
        apply Subtype.ext
        change (∑ j, fun q => ρ (ξ j q) *ᵥ ((fun i => v (j,i)) + fun i => v' (j,i))) = _
        simp only [mulVec_add,← Pi.add_def,Finset.sum_add_distrib]; rfl
      map_smul' := fun c v => by
        apply Subtype.ext
        change (∑ j, fun q => ρ (ξ j q) *ᵥ (c • fun i => v (j,i))) = _
        change _ = c • (∑ j, fun q => ρ (ξ j q) *ᵥ fun i => v (j,i))
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => funext fun q => mulVec_smul _ _ _ }
  have gv (v) (q) : (g v).val q = ∑ j, ρ (ξ j q) *ᵥ (fun i => v (j,i)) := by
    change (∑ j, fun z => ρ (ξ j z) *ᵥ fun i => v (j,i)) q = _
    rw [Finset.sum_apply]
  have gf (z : Z) : g (f z) = z - a (b z) := by
    apply Subtype.ext
    funext x
    refine Eq.trans ?_ ((h d ρ).2 _ (z - a (b z)).2 x).symm
    rw [gv]; rfl
  have fa (v) : f (a v) = 0 := by
    change read (a v - a (b (a v))) = 0
    rw [ba,sub_self,map_zero]
  let R := CocycleTrace.op (κ := fun g => ρ (κ g)) φ hc hI (ρ B)
    (fun q => by rw [← map_mul,hB,map_mul])
  have ta (v) : R (a v) = a (toLin' (ρ B) v) := by
    apply Subtype.ext
    funext q
    change ρ B *ᵥ ρ (1 - κ (φ q)) *ᵥ v = ρ (1 - κ q) *ᵥ ρ B *ᵥ v
    rw [mulVec_mulVec,mulVec_mulVec,← map_mul,← map_mul,mul_sub,sub_mul,
      mul_one,one_mul,hB]
  have p (m : ℕ) (z : Z) (q) : ((R^m) z).val q = ρ B ^ m *ᵥ z.val (φ^[m] q) := by
    induction m generalizing q with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,← mulVec_mulVec,
        Function.iterate_succ_apply,← ih];rfl
  have t : T = R ^ n := LinearMap.ext fun z => Subtype.ext (funext fun q =>
    (ht z q).trans (p n z q).symm)
  have mat : toLin' (bm ρ.toRingHom (reducedOperator κ ξ y w u φ B)) = f ∘ₗ R ∘ₗ g := by
    apply LinearMap.ext
    intro v
    funext x
    change (_ *ᵥ v) x =
      (ρ B *ᵥ (g v).val (φ (y x.1)) -
        ρ (1 - κ (y x.1)) *ᵥ ρ u *ᵥ ρ B *ᵥ (g v).val (φ w)) x.2
    simp only [gv,mulVec_sum,← Finset.sum_sub_distrib,mulVec_mulVec]
    simp only [Finset.sum_apply,Pi.sub_apply,
      mulVec,dotProduct,Fintype.sum_prod_type,bm,reducedOperator,of_apply,
      AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_sub,map_mul,Matrix.sub_apply,
      sub_mul,Finset.sum_sub_distrib]
  rw [t,← trace_toLin'_eq,← trace_toLin'_eq,toLin'_pow,toLin'_pow,mat]
  exact split_trace f g a b R (toLin' (ρ B)) fa gf ba ta n hn

open Lean in
run_cmd do
  for name in [``split_trace, ``reduced_trace] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
