/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:33:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeProEll
public import CatLib.FusionCategory.Frobenius.OneResidue

/-! # Integral and continuous coefficients on a free pro-ℓ quotient

Lift a finitely generated cocycle through the free profinite completion.
Elements of pro-q order for q different from ℓ act trivially on its
coefficients and therefore map to zero under the cocycle.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set
variable {B J V : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B]
  [AddCommGroup V] [Module ℂ V] {D : Set B} {x : J → B}
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {α : Representation ℂ B V}

namespace FreeAt

theorem induction_on (h : FreeAt ℓ D x) {C : B → Prop} (cl : IsClosed {g | C g})
    (one : C 1) (mul : ∀ b g, C b → C g → C (b*g)) (inv : ∀ b, C b → C b⁻¹)
    (ker : ∀ g ∈ D ∪ otherPrimes B ℓ, ∀ b : B, C (b*g*b⁻¹))
    (gen : ∀ i, C (x i)) (a : B) : C a := by
  let L : Subgroup B := ⟨⟨⟨{b | C b},fun {b g} => mul b g⟩,one⟩,fun {b} => inv b⟩
  have inc : ellKernel ℓ D ≤ L := by
    refine Subgroup.topologicalClosure_minimal _ ?_ cl
    exact (Subgroup.normalClosure_le_normal (N := L.normalCore)
      (fun g m b => ker g m b)).trans L.normalCore_le
  let π := ellMap ℓ D
  have closed : IsClosed (L.map π : Set (ellGroup ℓ D)) := (cl.isCompact.image ell_cont).isClosed
  obtain ⟨s,c,d,e,_⟩ := h.presentation
  obtain ⟨b,hb⟩ := d (π a)
  have m : s b ∈ L.map π := by
    refine closure_minimal ?_ (closed.preimage c) (incl_dense (FreeGroup J) b)
    rintro _ ⟨g,rfl⟩
    change s (incl _ g) ∈ L.map π
    induction g using FreeGroup.induction_on with
    | one => simp
    | of i => exact ⟨x i,gen i,(e i).symm⟩
    | inv_of i ih => rw [map_inv,map_inv]; exact Subgroup.inv_mem _ ih
    | mul u v hu hv => rw [map_mul,map_mul]; exact Subgroup.mul_mem _ hu hv
  rw [hb] at m
  obtain ⟨y,hy,eq⟩ := m
  have k := inc (show y⁻¹ * a ∈ ellKernel ℓ D from QuotientGroup.eq.mp eq)
  exact (show a ∈ L by simpa using L.mul_mem hy k)

theorem coefficients (c : PlaceContinuous κ.toRingHom α)
    (triv : ∀ g ∈ D ∪ otherPrimes B ℓ, α g = 1) :
    ∃ ρ : Representation ℂ (ellGroup ℓ D) V, PlaceContinuous κ.toRingHom ρ ∧
      ∀ b, ρ (ellMap ℓ D b) = α b := by
  have le : ellKernel ℓ D ≤ α.ker :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal
      (fun g m => triv g m)) (c.closed_equal (.const 1))
  let ρ := QuotientGroup.lift (ellKernel ℓ D) α le
  refine ⟨ρ,?_,fun _ => rfl⟩
  intro l
  exact (QuotientGroup.isQuotientMap_mk (ellKernel ℓ D)).continuous_iff.mpr (c l)

theorem assign [Finite J] [FiniteDimensional ℂ V] (h : FreeAt ℓ D x)
    (c : PlaceContinuous κ.toRingHom α) (triv : ∀ g ∈ D ∪ otherPrimes B ℓ, α g = 1)
    (v : J → V) :
    ∃ z ∈ vanishing κ.toRingHom α D, ∀ i, eval (x i) z = v i := by
  obtain ⟨s,a,b,e,w,le⟩ := h.presentation
  obtain ⟨ρ,d,q⟩ := coefficients c triv
  obtain ⟨u,g⟩ := free_cocycle (pull (pull ρ s) (incl (FreeGroup J))) v
  obtain ⟨r,j,t⟩ := extend_cocycle (κ := κ) (τ := pull ρ s) (d.comp a) u
  let y : adicCocycles κ.toRingHom (pull ρ s) := ⟨r,j⟩
  have ke : (s.ker : Set (completion (FreeGroup J))) ⊆
      closure (Subgroup.normalClosure (otherPrimes (completion (FreeGroup J)) ℓ) : Set _) := by
    rw [ellKernel,empty_union] at le
    exact le
  have k := vanish_of_generators s w ke y (by
    rintro m ⟨p,pr,ne,ph⟩
    have u : pull ρ s m = 1 := (congrArg ρ (w m ⟨p,pr,ne,ph⟩)).trans (map_one ρ)
    exact primary_cocycle_zero ((Nat.coprime_primes Fact.out pr).mpr ne) r j m ph u)
  obtain ⟨z,l⟩ := descend s a b y k
  let f : CoefficientMap (ellMap ℓ D) ρ α :=
    ⟨ell_cont,LinearMap.id,fun m v => congrArg (fun T : End ℂ V => T v) (q m)⟩
  refine ⟨f.cocycle κ.toRingHom z,fun m hm => ?_,fun i => ?_⟩
  · rw [CoefficientMap.eval_cocycle,ell_kill (Or.inl hm),eval_one,map_zero]
  rw [CoefficientMap.eval_cocycle,← e,l]
  exact (t _).trans (g i)

/-- A closed cocycle condition may be checked on the generators.
The action and cocycle are both trivial on the prescribed relations. -/
theorem propagate (h : FreeAt ℓ D x) (triv : ∀ g ∈ D ∪ otherPrimes B ℓ, α g = 1)
    {z : adicCocycles κ.toRingHom α} (m : z ∈ vanishing κ.toRingHom α D)
    {C : B → Prop} (cl : IsClosed {g | C g}) (mul : ∀ b g, C b → C g → C (b*g))
    (inv : ∀ b, C b → C b⁻¹) (zero : ∀ g, eval g z = 0 → C g)
    (gen : ∀ i, C (x i)) (a : B) : C a := by
  refine h.induction_on cl (zero _ (eval_one _)) mul inv (fun g hg b => zero _ ?_) gen a
  have t := triv g hg
  have e : eval g z = 0 := by
    rcases hg with hd | ⟨p,pr,ne,r⟩
    · exact m g hd
    exact primary_cocycle_zero ((Nat.coprime_primes Fact.out pr).mpr ne)
      z.val z.property g r t
  rw [law,law,e,map_zero,zero_add,map_mul,t,mul_one,← law,mul_inv_cancel,eval_one]

theorem finite [Finite J] [FiniteDimensional ℂ V] (h : FreeAt ℓ D x)
    (triv : ∀ g ∈ D ∪ otherPrimes B ℓ, α g = 1)
    (κ : ℂ ≃+* PadicAlgCl ℓ) :
    Module.Finite ℂ (vanishing κ.toRingHom α D) := by
  let L := vanishing κ.toRingHom α D
  let f := (LinearMap.pi (fun i => eval (κ := κ.toRingHom) (α := α) (x i))).comp L.subtype
  apply Module.Finite.of_injective f
  intro v w eq
  let z := v.val - w.val
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply adicCocycles.ext
  intro a
  rw [map_zero]
  refine h.propagate triv (z := z) (fun g m =>
    sub_eq_zero.mpr ((v.property g m).trans (w.property g m).symm))
    ((adicCocycles.continuous z).closed_equal (.const 0)) ?_ ?_ (fun _ e => e)
    (fun i => sub_eq_zero.mpr (congrFun eq i)) a
  · intro b g u v
    rw [law,u,v,map_zero,zero_add]
  intro b u
  have v := law z b⁻¹ b
  rwa [inv_mul_cancel,eval_one,u,map_zero,zero_add,eq_comm] at v

theorem finite_classes [Finite J] [FiniteDimensional ℂ V] (h : FreeAt ℓ D x)
    (triv : ∀ g ∈ D ∪ otherPrimes B ℓ, α g = 1) (κ : ℂ ≃+* PadicAlgCl ℓ) :
    FiniteDimensional ℂ (vanishingClasses κ.toRingHom α D) := by
  have := h.finite triv κ
  exact Module.Finite.map _ _

end FreeAt

end CatLib.Frobenius.External.Companion
