/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:58:20 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FirstLayer
public import CatLib.HopfAlgebra.CoradicalGenerators
public import CatLib.HopfAlgebra.TriangularDecomposition

/-! # The first coradical stage from the two quantum Borels -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Coalgebra CoradicalGenerators TriangularDecomposition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {ι : Type*} {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    {D : Datum k ι} (π : U D →ₐc[k] H)

theorem first_map {V : Type*} [AddCommGroup V] [Module k V] [Coalgebra k V]
    (p : H →ₗc[k] V) {x : H} (h : x ∈ TaftWilson.firstSpan k H) :
    p x ∈ coalgebraCoradicalFiltration k V 1 := by
  apply TaftWilson.firstSpan_le
  induction h using Submodule.span_induction with
  | mem x h =>
    apply Submodule.subset_span
    rcases h with ⟨g,rfl⟩|⟨g,t,s⟩
    · exact Or.inl ⟨⟨_,g.isGroupLikeElem_val.map p⟩,rfl⟩
    · exact Or.inr ⟨⟨_,g.isGroupLikeElem_val.map p⟩,⟨_,t.isGroupLikeElem_val.map p⟩,s.map p⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

theorem layer_first (v : Direction ι × GroupLike k H) :
    layerVector π v ∈ TaftWilson.firstSpan k H := by
  apply Submodule.subset_span
  obtain ⟨a,g⟩ := v
  by_cases ha : a = none
  · subst a
    exact Or.inl ⟨g,by simp [layerVector,direction]⟩
  obtain ⟨s,t,h⟩ := direction_skew π a ha
  refine Or.inr ⟨g*s,g*t,?_⟩
  change IsSkewPrimitiveElem k _ _ (g.val * π (direction D a))
  apply IsSkewPrimitiveElem.of_comul_eq_tmul_add_tmul
    (g*s).isGroupLikeElem_val.counit_eq_one (g*t).isGroupLikeElem_val.counit_eq_one
  rw [Bialgebra.comul_mul,g.isGroupLikeElem_val.comul_eq_tmul_self,h.comul_eq_tmul_add_tmul,
    mul_add,Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul]
  rfl

def halfIndex (sign : Bool) (v : GroupLike k H × Option ι) : Direction ι × GroupLike k H :=
  (v.2.map (fun i => (i,sign)),v.1)

theorem halfIndex_injective (sign : Bool) :
    Function.Injective (halfIndex (k := k) (H := H) (ι := ι) sign) := by
  rintro ⟨g,_|i⟩ ⟨h,_|j⟩ <;> simp [halfIndex]; aesop

/-- A Borel inclusion and the projection supplied by triangular decomposition.
The dual algebra has toral generators and one radical generator per node. -/
structure Half (sign : Bool) (B : Type*) [AddCommGroup B] [Module k B] [Coalgebra k B] where
  incl : B →ₗc[k] H
  proj : H →ₗc[k] B
  fixes : ∀ v, incl (proj (layerVector π (halfIndex sign v))) = layerVector π (halfIndex sign v)
  dual : Presentation k B (GroupLike k H) ι

variable {π} {sign : Bool} {B : Type*} [AddCommGroup B] [Module k B] [Coalgebra k B]
    (b : Half π sign B)

theorem Half.fixed (g : GroupLike k H) : b.incl (b.proj g.val) = g.val := by
  simpa [halfIndex,layerVector,direction] using b.fixes (g,none)

variable [FiniteDimensional k H]

theorem Half.mem [Finite ι] [FiniteDimensional k B]
    (li : LinearIndependent k (layerVector π)) {x : H} (hx : x ∈ TaftWilson.firstSpan k H) :
    b.incl (b.proj x) ∈ layer π := by
  have : Finite (GroupLike k H) := finite_groupLike k H
  have h := li.comp _ (halfIndex_injective sign)
  have e := image_eq_span b.incl.toLinearMap _ h (fun v =>
    ⟨_,first_map b.proj (layer_first π (halfIndex sign v)),b.fixes v⟩) b.dual
  have t : b.incl (b.proj x) ∈ (coalgebraCoradicalFiltration k B 1).map b.incl.toLinearMap :=
    ⟨_,first_map b.proj hx,rfl⟩
  rw [e] at t
  exact Submodule.span_mono (Set.range_comp_subset_range _ _) t

namespace Borel

variable {P N : Type*} [AddCommGroup P] [Module k P] [Coalgebra k P]
    [AddCommGroup N] [Module k N] [Coalgebra k N]
    (pos : Half π true P) (neg : Half π false N)

local notation "p₊" => pos.incl.comp pos.proj
local notation "p₋" => neg.incl.comp neg.proj
local notation "r₀" => CoalgHom.comp (p₊) (p₋)

/-- The formulas for projecting a product of a positive and a negative
Borel element to either factor, retaining the torus of the other. -/
structure Products : Prop where
  onto : Function.Surjective (product pos.incl neg.incl)
  plus : ∀ x y, (p₊) (pos.incl x * neg.incl y) = pos.incl x * (r₀) (neg.incl y)
  both : ∀ x y, (r₀) (pos.incl x * neg.incl y) = (r₀) (pos.incl x) * (r₀) (neg.incl y)
  minus : ∀ x y, (p₋) (pos.incl x * neg.incl y) = (r₀) (pos.incl x) * neg.incl y

variable [FiniteDimensional k P] [FiniteDimensional k N]

theorem coradical [Finite ι] (h : Products pos neg)
    (pt : IsPointedCoalgebra k H) (li : LinearIndependent k (layerVector π)) :
    coalgebraCoradicalFiltration k H 1 ≤ layer π := by
  have e := reconstruction _ _ _ _ _ h.onto h.plus h.both h.minus
  have a (g : GroupLike k H) : (p₊) g.val = g.val := pos.fixed g
  have b (g : GroupLike k H) : (p₋) g.val = g.val := neg.fixed g
  intro x hx
  have c (g : GroupLike k H) : (r₀) g.val = g.val := by rw [CoalgHom.comp_apply,b,a]
  have eq := first_order _ _ _ pt e (fun g => (a g).trans (c g).symm)
    (fun g => (b g).trans (c g).symm) hx
  rw [TaftWilson.coradical_one_eq_span pt] at hx
  have t := first_map (p₋) hx
  rw [TaftWilson.coradical_one_eq_span pt] at t
  exact eq.symm ▸ (show (p₊) x - (r₀) x + (p₋) x ∈ layer π from
    Submodule.add_mem _ (Submodule.sub_mem _ (pos.mem li hx) (pos.mem li t)) (neg.mem li hx))

variable [Fintype ι] [DecidableEq ι] [IsAlgClosed k]

theorem simple (h : Products pos neg) {l : ℕ} (hq : IsPrimitiveRoot D.q l)
    (hd : ∀ i, (D.d i).Coprime l) (det : l.Coprime D.A.det.natAbs)
    (odd : Odd l) (hl : 1 < l) (surj : Function.Surjective π)
    (fin : D.A.IsFiniteCartan) (conn : D.A.IsIndecomposable)
    (powK : ∀ i, π (K D i)^l = 1)
    {L : Type u} [Ring L] [HopfAlgebra k L] (f : H →ₐc[k] L)
    (nontriv : f.toAlgHom ≠ (Algebra.ofId k L).comp (Bialgebra.counitAlgHom k H)) :
    Function.Injective f := by
  apply simple_of_layer π hq hd det odd hl surj fin conn powK f nontriv
  exact coradical pos neg h (SkewGeneration.pointed (skew_generated π surj))
    (LinearIndependent.of_comp f.toLinearMap
      (layer_independent π hq hd det odd hl surj fin conn powK f nontriv))

end Borel

end CatLib.QuantumGroup
