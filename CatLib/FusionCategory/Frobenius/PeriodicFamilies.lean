/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:50:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PeriodicTests

/-! # One test for a finite family with different Frobenius periods -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association

open Sphere Hodge Hodge.Weighted groupCohomology
variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
    {D : Pencil.Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}

theorem return_multiple (e : ∀ g, U * ρ g = ρ (σ^[k] g) * U)
    (m : ℕ) (g : GroupOf r n) : U ^ m * ρ g = ρ (σ^[k*m] g) * U ^ m := by
  induction m with
  | zero => simp
  | succ m h =>
    rw [pow_succ',mul_assoc,h,← mul_assoc,e,mul_assoc,Nat.mul_succ,add_comm,
      iterate_add_apply]

variable {ι : Type} [Fintype ι] {A : ι → Representation ℂ (Ordered r n) V}

theorem PeriodicAt.bundle [FiniteDimensional ℂ V] (h : ∀ i, PeriodicAt κ p σ (A i)) :
    PeriodicAt κ p σ (Hodge.Weighted.bundle A) := by
  choose R c e a k pos L u m using h
  have eq : discrete (Hodge.Weighted.bundle R) = Hodge.Weighted.bundle A :=
    congrArg Hodge.Weighted.bundle (funext e)
  let t := ∏ i, k i
  have d (i) : k i ∣ t := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
  choose s b using d
  let W : End ℂ (ι → V) := LinearMap.pi fun i =>
    ((L i ^ s i : End ℂ V)).comp (LinearMap.proj i)
  have inj : Injective W := by
    intro x y l
    funext i
    exact ((End.isUnit_iff _).mp ((u i).pow (s i))).1 (congrFun l i)
  refine ⟨_,Orbit.bundle_cont c,eq,Orbit.bundle_avoids a,t,Finset.prod_pos (fun i _ => pos i),
    W,(End.isUnit_iff _).mpr ⟨inj,LinearMap.surjective_of_injective inj⟩,?_⟩
  intro g
  apply LinearMap.ext
  intro v
  funext i
  rw [b i]
  exact LinearMap.congr_fun (return_multiple (m i) (s i) g) (v i)

open External

variable [FiniteDimensional ℂ V] {B : ι → Representation ℂ (Ordered r 5) V}

theorem PeriodicComparison.samples (h : PeriodicComparison (bundle B)) (hr : 0 < r)
    (s : ∀ i, (B i).IsSemisimpleRepresentation)
    (d : ι → Sample r V) (e : ∀ i, (d i).ρ = B i) :
    ∃ μ : Weighted.Weights (Ordered r 4), ∀ i, (d i).Solves μ := by
  obtain ⟨μ,c⟩ := (h.five hr (bundle_ss s)).2
  have x := c (batch d) (congrArg bundle (funext e))
  exact ⟨μ,component d x⟩

/-- A place and an action may be chosen separately for each finite
family, and the return time can depend on every member of the family. -/
theorem pentagon_on (P : Representation ℂ (Ordered r 5) V → Prop) (hr : 0 < r)
    (fami : ∀ {J : Type} [Fintype J] (R : J → Representation ℂ (Ordered r 5) V),
      (∀ j, P (R j)) → PeriodicComparison (bundle R)) :
    ∃ S : FourForms V r, ∀ π : Representation ℂ (Ordered r 5) V,
      π.IsSemisimpleRepresentation → P π →
      ∃ h : EdgeSemisimple π Five.chart, SimpleTests S π Five.chart h := by
  have h (π : Representation ℂ (Ordered r 5) V) (s : π.IsSemisimpleRepresentation)
      (e : P π) : EdgeSemisimple π Five.chart :=
    Orbit.edges ((fami (fun _ : Unit => π) fun _ => e).five hr (bundle_ss (fun _ => s))).1 ()
  let I := {d : Sample r V // P d.ρ}
  have q : ∃ μ : Weighted.Weights (Ordered r 4), ∀ i : I, i.val.Solves μ := by
    simp only [Sample.solves_iff]
    apply simultaneous_mod (fun i : I => i.val.column) (fun _ => Sample.rhs V)
      (fun i => i.val.residual)
    intro u
    obtain ⟨μ,t⟩ := (fami (fun i : u => i.val.val.ρ) fun i => i.val.property).samples hr
      (fun i => i.val.val.ss) (fun i => i.val.val) (fun _ => rfl)
    exact ⟨μ,fun i m => (i.val.solves_iff _).mp (t ⟨i,m⟩)⟩
  obtain ⟨μ,t⟩ := q
  by_cases m : ∃ π : Representation ℂ (Ordered r 5) V, π.IsSemisimpleRepresentation ∧ P π
  · obtain ⟨π,s,y⟩ := m
    have l : Weighted.System μ V :=
      ⟨fun τ e b => (t ⟨⟨π,s,0,τ,e,b,0⟩,y⟩).start,
        fun τ e z => (t ⟨⟨π,s,0,τ,e,0,z⟩,y⟩).norm⟩
    refine ⟨l.forms,fun τ v w => (compatible_iff_simple _ τ _ hr v).mp ?_⟩
    have j : EdgeSemisimple τ Five.chart := h τ v w
    refine (Hodge.compatible_iff _ _ _).mpr ⟨j,fun b => ?_⟩
    let i := Polygon.side0
    obtain ⟨u,a⟩ := (t ⟨⟨τ,v,b,τ.comp (Five.chart.edge r i),j i,0,0⟩,w⟩).corners
    exact ⟨u,(primitives l j).mpr a⟩
  obtain ⟨o⟩ := Hodge.fourForms_nonempty hr V
  exact ⟨o,fun π s y => (m ⟨π,s,y⟩).elim⟩

theorem Testing.periodic_pentagon {D : Pencil.Chart first (GroupOf r 5)}
    {σ : GroupOf r 5 →ₜ* GroupOf r 5} (t : Testing κ p r 5 D f σ) (hr : 0 < r)
    (q : D.GoodPrime p) (ne : ℓ ≠ p)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ S : FourForms V r, ∀ π : Representation ℂ (Ordered r 5) V,
      π.IsSemisimpleRepresentation → PeriodicAt κ p σ π →
      ∃ h : EdgeSemisimple π Five.chart, SimpleTests S π Five.chart h :=
  pentagon_on _ hr (fun _ e => ⟨ℓ,‹_›,κ,p,D,f,σ,t,q,ne,PeriodicAt.bundle e⟩)

end Association

end CatLib.Frobenius.Growth
