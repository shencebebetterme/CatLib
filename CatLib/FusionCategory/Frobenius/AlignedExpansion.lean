/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:41:58 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.AbelianRestriction
public import CatLib.FusionCategory.Frobenius.FiveVariations

/-! # One expansion for ordered configurations and their four-point sections

Choose the coefficient prime and the same arithmetic word for the
configuration and the two generators on four points. Translate the
five-point action by a power, solve on a torsion fiber and pull back.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {G F I V : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V]
    {b : Basis I ℂ V} {τ : Representation ℂ G V}


open Association Sphere Hodge Hodge.Weighted External
variable {r n : ℕ} [TopologicalSpace F] [Finite F] [DiscreteTopology F]

theorem aligned_expansion (a : UniformOrdered r) (hr : 0 < r) (hn : 0 < n)
    (κ : ℂ ≃+* PadicAlgCl ℓ) {q : GroupOf r n →ₜ* F} (s : Surjective q)
    {U : Set FreePair} (u : U ∈ 𝓝 1) (m : ℕ) :
    ∃ (p : ℕ) (D : Pencil.Chart Growth.first (GroupOf r n)) (f : FreePair)
      (σ : GroupOf r n →ₜ* GroupOf r n) (δ : GroupOf r 4 →ₜ* GroupOf r 4) (k : ℕ),
      Testing κ p r n D f σ ∧ Move.Aligned f δ ∧ ExpandsOver κ q σ k ∧
        D.GoodPrime p ∧ ℓ ≠ p ∧ f ∈ U ∧ m ≤ p := by
  have c := perm_cont κ q
  obtain ⟨d,test⟩ := a
  let D := d n hn
  obtain ⟨N,bound⟩ := eventually_atTop.mp (eventually_avoids c)
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes
    (max (max N m) (max ℓ (Nat.card (Equiv.Perm D.Sheets))+1))
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp (inter_mem u (close_splits q))
  obtain ⟨f,w,v⟩ := test ℓ κ p h (by omega) W op one
  obtain ⟨σ,t⟩ := v n hn
  obtain ⟨γ,l⟩ := v 4 (by decide)
  obtain ⟨δ,z⟩ := Move.aligned l
  have e := t.fixes_quotient q (sub w).2
  have b : D.GoodPrime p := ⟨h,by omega⟩
  obtain ⟨k,hk,y⟩ := kernel_weights t hr b (by omega) c (bound p (by omega) h)
    (fun g => perm_eq (e g))
  exact ⟨p,D,f,σ,δ,k,t,z,expands_of_kernel s e hk y,b,by omega,(sub w).1,by omega⟩

variable [FiniteDimensional ℂ V] {R : Representation ℂ (GroupOf r 5) V}
  {q : GroupOf r 5 →ₜ* F}

theorem Diagonal.five [Finite I] (d : Diagonal κ q R b)
    (o : Surjective q) (s : (discrete R).IsSemisimpleRepresentation)
    (w : UniformOrdered r) (hr : 0 < r) : Move.AtPlace κ (discrete R) := by
  obtain ⟨p,D,f,σ,δ,k,t,a,e,_⟩ := aligned_expansion w hr (by decide) κ o univ_mem 0
  obtain ⟨A,h,m,z⟩ := d.family e
  obtain ⟨j,μ,l⟩ := Table.torsion (w.at_length (by decide)) hr h z
  rw [m] at l
  have edge : EdgeSemisimple (translate σ R (k*j)) Five.chart := by
    intro i u v y
    exact d.virtual.restriction ((discrete_ss d.cont).mpr s)
      ((Pencil.power σ.toMonoidHom (k*j)).comp
        ((External.Companion.incl _).comp (Five.chart.edge r y)))
  exact Classical.byContradiction fun bad =>
    Move.iterate hr a t d.cont bad (k*j) (l.at_place κ hr edge)

end CatLib.Frobenius.Growth.Torus
