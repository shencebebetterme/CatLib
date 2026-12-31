/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:50:39 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.InterpolatedFans

/-! # Generic semisimplicity from the trace pairing

Choose a basis for the image algebra at a torsion point of maximal
rank. Independence of its trace rows persists on a common open set.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights Association Sphere
open scoped TensorProduct
variable {ℓ r n k m : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V W G : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : GroupOf r n →ₜ* GroupOf r n} {R : Representation ℂ (GroupOf r n) V}
    {T : Representation ℂ (GroupOf r n) W}
    {A : Representation ℂ (Ordered r n) V} {B : Representation ℂ (Ordered r n) W}


open groupCohomology Hodge Hodge.Weighted External
variable {U : Type} [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {η : Representation ℂ G U}
  {μ : Hodge.Weighted.Weights (Ordered r 4)}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {p : ℕ} {D : Pencil.Chart Growth.first (GroupOf r n)} {f : FreePair}


variable {I : Type}

theorem Generic.all [Finite I] {P : I → Point κ → Prop} (a : ∀ i, Generic (P i)) :
    Generic (fun φ => ∀ i, P i φ) := by
  let := Fintype.ofFinite I
  suffices ∀ s : Finset I, Generic (fun φ => ∀ i ∈ s, P i φ) by
    simpa only [Finset.mem_univ,forall_const] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,fun _ _ => by simp⟩
  | insert i s _ ih =>
    exact ((a i).and ih).mono fun _ h j hj => by
      rcases Finset.mem_insert.mp hj with rfl|m
      · exact h.1
      exact h.2 _ m

def testRows (π : Representation ℂ G V) (b : I → G) : End ℂ V →ₗ[ℂ] (I → ℂ) :=
  LinearMap.pi fun i => (LinearMap.trace ℂ V).comp (LinearMap.mulLeft ℂ (π (b i)))

theorem trace_test {b : I → G} (span : Submodule.span ℂ (range (π ∘ b)) =
    Submodule.span ℂ (range π)) (l : LinearIndependent ℂ (π ∘ b)) [Fintype I] :
    π.IsSemisimpleRepresentation ↔ LinearIndependent ℂ (testRows π b ∘ (π ∘ b)) := by
  rw [semisimple_iff_trace_separates]
  constructor
  · intro h
    apply l.map
    rw [span]
    apply Submodule.disjoint_def.mpr
    intro X x y
    refine h X x fun Y m => ?_
    let f := (LinearMap.trace ℂ V).comp (LinearMap.mulRight ℂ X)
    have le : Submodule.span ℂ (range π) ≤ f.ker := by
      rw [← span]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun (LinearMap.mem_ker.mp y) i
    exact le m
  intro t X x h
  have d : Disjoint (Submodule.span ℂ (range (π ∘ b))) (testRows π b).ker := by
    apply Submodule.disjoint_ker_of_finrank_le
    rw [Submodule.map_span,← range_comp]
    exact (linearIndependent_iff_card_eq_finrank_span.mp l).symm.le.trans
      (linearIndependent_iff_card_eq_finrank_span.mp t).le
  rw [span] at d
  exact Submodule.disjoint_def.mp d X x (LinearMap.mem_ker.mpr
    (funext fun i => h _ (Submodule.subset_span (mem_range_self (b i)))))

theorem generic_semi {Y : Point κ → Representation ℂ G V} (h : VariesAction Y)
    (s : ∀ χ, (Y (atRoots κ χ)).IsSemisimpleRepresentation) :
    Generic fun φ => (Y φ).IsSemisimpleRepresentation := by
  have v (g) : Varies fun φ => Y φ g := Varies.hom (h g)
  obtain ⟨d,m⟩ := rank_open (u := fun φ g => Y φ g) v
  obtain ⟨_,χ,_,j⟩ := m.pair
  obtain ⟨I,b,_,a,l⟩ := exists_linearIndependent' ℂ (Y (atRoots κ χ))
  let := l.finite
  let := Fintype.ofFinite I
  have p (i) : Varies fun φ => (testRows (Y φ) b ∘ (Y φ ∘ b)) i := by
    refine Varies.pi fun k => ?_
    have r := (v (b k * b i)).map (LinearMap.trace ℂ V)
    simp_rw [map_mul] at r
    exact r
  have y := independent_open (u := fun φ => testRows (Y φ) b ∘ (Y φ ∘ b)) p
    ((trace_test a l).mp (s χ))
  refine (m.and y).mono fun φ t => ?_
  have e : LinearIndependent ℂ (Y φ ∘ b) := LinearIndependent.of_comp (testRows (Y φ) b) t.2
  have q : Submodule.span ℂ (range (Y φ ∘ b)) = Submodule.span ℂ (range (Y φ)) := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (range_comp_subset_range _ _))
    rw [t.1]
    refine (linearIndependent_iff_card_eq_finrank_span.mp e).symm.trans
      ((linearIndependent_iff_card_eq_finrank_span.mp l).trans ?_)
    change finrank ℂ (Submodule.span ℂ (range (Y (atRoots κ χ) ∘ b))) = d
    rw [a,j]
  exact (trace_test q e).mpr t.2


theorem Interpolation.semi (h : Interpolation κ σ R k) (t : Testing κ p r n D f σ)
    (c : PlaceContinuous κ.toRingHom R) : (discrete R).IsSemisimpleRepresentation := by
  obtain ⟨j,_,m,_⟩ := (generic_semi h.varies (fun χ => (h.roots χ).1)).pair
  exact (RepresentationTheory.semisimple_iff_of_span_eq _ _ (translate_span t c (k*j))).mp
    ((h.time j).semi m)

theorem InterpolableAt.semi (h : InterpolableAt κ A) (w : WeightedOrdered r n) :
    A.IsSemisimpleRepresentation := by
  obtain ⟨R,c,rfl,m,a⟩ := h
  obtain ⟨d,test⟩ := w
  obtain ⟨p,hp,b⟩ := Nat.exists_infinite_primes (max m (max ℓ (Nat.card (Equiv.Perm d.Sheets))+1))
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp a
  obtain ⟨f,v,σ,t⟩ := test ℓ κ p b (by omega) W op one
  obtain ⟨k,_,y⟩ := sub v p d σ t ⟨b,by omega⟩ (by omega) (by omega)
  obtain ⟨x⟩ := y 1 Nat.one_pos
  exact x.semi t c

theorem Interpolable.semi (h : Interpolable A) (w : WeightedOrdered r n) :
    A.IsSemisimpleRepresentation := by
  obtain ⟨P,i,v⟩ := h
  obtain ⟨ℓ,o,κ,q⟩ := BoundedPlace.finite P i
  exact (v ℓ κ q).semi w
end CatLib.Frobenius.Growth.Torus
