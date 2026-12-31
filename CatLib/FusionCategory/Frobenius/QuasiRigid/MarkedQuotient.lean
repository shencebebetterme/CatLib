/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:25:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedResidues

/-! # Recover marked inertia on the group above a pro-ℓ quotient
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {B E : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {ℓ : ℕ} [Fact ℓ.Prime] {S D : Set B} {t : B} {r : B →* E}
  {n m : ℕ} {a : Fin n → B} {u : Fin n → E} {x : Fin m → E}

namespace ResidueQuotient

variable (q : ResidueQuotient ℓ S ∅ r)
include q

omit [IsTopologicalGroup E] [T2Space E] in
theorem kernel_le : r.ker ≤ ellKernel ℓ S := by
  intro g hg
  by_contra ne
  let f := ellMap ℓ S
  have h : f g ≠ 1 := fun e => ne ((QuotientGroup.eq_one_iff _).mp e)
  obtain ⟨N,l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_ne_fun (continuous_const (y := f g)) continuous_id) h
  let v := QuotientGroup.mk' N.toSubgroup
  have vr : IsOpen ((v.comp f).ker : Set B) := by
    have e : ((v.comp f).ker : Set B) = f ⁻¹' (N : Set (ellGroup ℓ S)) :=
      Set.ext fun x => QuotientGroup.eq_one_iff _
    rw [e]
    exact N.isOpen.preimage ell_cont
  obtain ⟨w,_,e⟩ := q.descent _ (ell_quotient N) (v.comp f) vr
    (fun x m => by rw [MonoidHom.comp_apply,show f x = 1 from ell_kill (.inl m),map_one])
  have m : v (f g) = 1 := by
    change (v.comp f) g = 1
    rw [← e,MonoidHom.comp_apply,show r g = 1 from hg,map_one]
  exact l ((QuotientGroup.eq_one_iff _).mp m) rfl

theorem generated {x g b : B}
    (h : r (b*g*b⁻¹) ∈ (Subgroup.zpowers (r x)).topologicalClosure) :
    GeneratedAt ℓ S x g := by
  refine ⟨b,fun L cl le m => ?_⟩
  have inc : (Subgroup.zpowers (r x)).topologicalClosure ≤ L.map r :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr ⟨x,m,rfl⟩)
      (q.cont.isClosedMap _ cl)
  obtain ⟨y,hy,e⟩ := inc h
  have k : y⁻¹ * (b*g*b⁻¹) ∈ r.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
  simpa only [mul_inv_cancel_left] using L.mul_mem hy (le (q.kernel_le k))

omit [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B] [T2Space E] [Fact ℓ.Prime]
    [IsTopologicalGroup B] [IsTopologicalGroup E] in
theorem mark (e : ∀ i, r (a i) = u i) :
    ResidueQuotient ℓ (S ∪ Set.range a) (Set.range u) r := by
  refine ⟨q.cont,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨a i,.inr (Set.mem_range_self _),e i⟩
  · intro L norm cl sub g m
    rcases m with m|⟨i,rfl⟩
    · exact q.inertia L norm cl (empty_subset _) g m
    rw [e]
    exact sub (Set.mem_range_self _)
  intro F _ _ p f o h
  exact q.descent F p f o (fun g m => h g (.inl m))

end ResidueQuotient


omit [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B]
  [T2Space E] in
theorem ResidueQuotient.pull_marks (q : ResidueQuotient ℓ S ∅ r)
    (onto : Surjective r) (sub : S ⊆ D)
    (e : ∀ i, r (a i) = u i) (inc : Set.range a ⊆ D)
    (gen : ∀ g ∈ D, g ∈ S ∨ ∃ i, GeneratedAt ℓ S (a i) g)
    (fr : FreeAt ℓ ∅ (Sum.elim u x)) (sum : SumRelation ℓ ∅ u (r t))
    (res : FiniteResidues ℓ (Set.range u) (r t)) :
    MarkedResidues ℓ S D t := by
  choose y ey using fun i => onto (x i)
  have p := q.mark e
  refine ⟨sub,n,m,a,y,q.free fr (fun i => ?_),inc,gen,?_,p.cyclic res.relation,
    p.covers res.cover⟩
  · cases i with
    | inl i => exact e i
    | inr i => exact ey i
  intro d
  obtain ⟨b,h⟩ := q.character d
  have k := sum b
  simp only [← e,h] at k
  exact k

end CatLib.Frobenius.External.Companion
