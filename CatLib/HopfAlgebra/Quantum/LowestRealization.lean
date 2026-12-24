/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:01:39 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.LowestDescent
public import CatLib.RepresentationTheory.CyclicCoefficient

/-! # Cyclic quantum modules from a prescribed torus character -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Borel.Canonical
open Module HopfAlgebra Coalgebra WithConv SkewGeneration TriangularDecomposition CoradicalGenerators
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] {ι : Type*}
    {D : Datum k ι} (π : U D →ₐc[k] H)

open CyclicCoefficient

def word (u : List (Generator ι)) : H := (u.map (fun i => π (gen D i))).prod

theorem word_span (surj : Function.Surjective π) :
    Submodule.span k (Set.range (word π)) = ⊤ := by
  apply top_unique
  intro h ht
  clear ht
  obtain ⟨x,rfl⟩ := surj h
  have hx : x ∈ (Algebra.adjoin k (Set.range (gen D))).toSubmodule := by
    rw [adjoin_range_gen]; trivial
  rw [Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a
  | mem z hz =>
    apply Submodule.subset_span
    induction hz using Submonoid.closure_induction_left with
    | one => exact ⟨[],by simp [word]⟩
    | mul_left a ha b _ ih =>
      obtain ⟨i,rfl⟩ := ha
      obtain ⟨l,e⟩ := ih
      exact ⟨i::l,by rw [map_mul,← e]; simp [word]⟩

structure LowestForm (w : ι → kˣ) where
  c : H →ₗ[k] k
  one : c 1 = 1
  raise : ∀ i x, c (π (E D i) * x) = 0
  lower : ∀ i x, c (x * π (F D i)) = 0
  weight : ∀ i x, c (x * π (K D i)) = c x * w i

namespace LowestForm
variable {π} {w : ι → kˣ} (f : LowestForm π w)

abbrev V := space f.c
abbrev ρ := action f.c
abbrev v := vector f.c 1
abbrev ev := coordinate f.c

theorem normalized : f.ev f.v = 1 := by
  change (vector f.c 1).val 1 = _
  rw [vector_apply,one_mul,f.one]

theorem low (i : ι) : f.ρ (π (F D i)) f.v = 0 := by
  ext x
  rw [act,vector_apply,mul_one,f.lower]; rfl

theorem eigen (i : ι) : f.ρ (π (K D i)) f.v = (w i:k) • f.v := by
  ext x
  change (action f.c _ (vector f.c 1)).val x = (w i:k) * (vector f.c 1).val x
  rw [act,vector_apply,vector_apply,mul_one,mul_one,f.weight,mul_comm]

theorem top (i : ι) (y : f.V) : f.ev (f.ρ (π (E D i)) y) = 0 := by
  obtain ⟨a,rfl⟩ := cyclic f.c y
  change coordinate f.c (action f.c _ (action f.c a _)) = _
  rw [← End.mul_apply,← map_mul,realize,f.raise]

theorem nontrivial (moves : ∃ i, w i ≠ 1) :
    f.ρ ≠ (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H) := by
  rintro e
  obtain ⟨i,hi⟩ := moves
  have q := f.eigen i
  rw [e] at q
  change (counit (R:=k) (π (gen D (.K i)))) • f.v = _ at q
  rw [CoalgHomClass.counit_comp_apply,counit_gen,show epsilon k (.K i) = (1:k) from rfl,one_smul] at q
  apply hi
  apply Units.ext
  have b := congrArg f.ev q.symm
  simpa only [map_smul,f.normalized,smul_eq_mul,mul_one,Units.val_one] using b

def gram (u t : List (Generator ι)) : k := f.c (word π t * word π u)

theorem dimension (surj : Function.Surjective π) :
    finrank k f.V = finrank k (Submodule.span k (Set.range f.gram)) :=
  CyclicCoefficient.dimension f.c (word π) (word_span π surj)

end LowestForm

variable [IsAlgClosed k] [FiniteDimensional k H] [Fintype ι] [DecidableEq ι]
    (pair : Paired π) {l : ℕ} (hq : IsPrimitiveRoot D.q l)
    (hd : ∀ i, (D.d i).Coprime l) (det : l.Coprime D.A.det.natAbs) (odd : Odd l)
    (surj : Function.Surjective π) (fin : D.A.IsFiniteCartan) (conn : D.A.IsIndecomposable)
    (powK : ∀ i, π (K D i)^l = 1)
    (large : (BialgHom.id k H).toAlgHom ≠ (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H))

include pair hq hd det odd surj fin conn powK large


theorem realize_weight (hl : 1 < l) (w : ι → kˣ) (period : ∀ i, w i ^ l = 1) :
    Nonempty (LowestForm π w) := by
  obtain ⟨c,one,up,dn,wt⟩ := lowest_form π pair hq hd det odd surj fin conn powK large hl w period
  exact ⟨⟨c,one,up,dn,wt⟩⟩

end CatLib.QuantumGroup.Borel.Canonical
