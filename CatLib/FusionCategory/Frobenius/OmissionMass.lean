/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:23:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimultaneousPrimitives

/-! # Dimensions of fixed spaces for simultaneous omissions -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.Defect
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "T" => bothEnds (S := S) n r


def directions (R : Set S) : Submodule ℂ B where
  carrier := {v | ∀ i j : S, i ∈ R → j ∈ R → B.ρ (T i j) v = v}
  zero_mem' := fun _ _ _ _ => map_zero _
  add_mem' := fun {x y} hx hy i j a c => by rw [map_add,hx i j a c,hy i j a c]
  smul_mem' := fun t x hx i j a c => by rw [map_smul,hx i j a c]

variable [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible)

include ok size hr irr in
theorem finite : FiniteDimensional ℂ (invisible B) := by
  let f := S.orderIsoOfFin rfl
  have gap (a b : Fin S.card) (h : a.val+1 = b.val) : Gap (f a) (f b) := by
    refine ⟨f.strictMono (by omega),fun x => ?_⟩
    obtain ⟨k,rfl⟩ := f.surjective x
    exact (show k ≤ a ∨ b ≤ k by omega).imp (fun e => f.monotone e) (fun e => f.monotone e)
  let i : Fin S.card := ⟨0,by omega⟩
  let m : Fin S.card := ⟨1,by omega⟩
  let j : Fin S.card := ⟨2,by omega⟩
  obtain ⟨L,hL⟩ := embedding B ok size hr irr (gap i m rfl) (gap m j rfl)
  exact FiniteDimensional.of_injective (L.comp (LinearMap.inl ℂ _ _))
    (fun _ _ e => congrArg Prod.fst (hL e))

variable {B} (s : Section B)

include ok size in
theorem Section.count [FiniteDimensional ℂ (invisible B)] {R : Set S}
    {i : S} (hi : i ∉ R) :
    finrank ℂ (s.solutions R) = finrank ℂ (directions B R) + finrank ℂ (invisible B) := by
  let P := (LinearMap.snd ℂ B (invisible B)).comp (s.solutions R).subtype
  have ontoP : Function.Surjective P := by
    intro x
    obtain ⟨v,hv⟩ := (s.localClass x).primitive ok size i
    exact ⟨⟨(v,x),fun a c ha hc => hv a c (fun e => hi (e ▸ ha)) (fun e => hi (e ▸ hc))⟩,rfl⟩
  have equiv : finrank ℂ (LinearMap.ker P) = finrank ℂ (directions B R) := by
    let inc : directions B R →ₗ[ℂ] LinearMap.ker P := {
      toFun u := ⟨⟨(u.val,0),by
        intro a c ha hc
        change B.ρ _ u.val - u.val = s.lift 0 _
        rw [u.property a c ha hc,sub_self,map_zero]
        rfl⟩,rfl⟩
      map_add' _ _ := Subtype.ext (Subtype.ext (Prod.ext rfl (zero_add _).symm))
      map_smul' _ _ := Subtype.ext (Subtype.ext (Prod.ext rfl (smul_zero _).symm)) }
    have bij : Function.Bijective inc := by
      constructor
      · intro u v h
        exact Subtype.ext (congrArg (fun z : LinearMap.ker P => z.val.val.1) h)
      rintro ⟨⟨⟨v,x⟩,h⟩,e⟩
      change x = 0 at e
      subst x
      refine ⟨⟨v,?_⟩,rfl⟩
      intro a c ha hc
      have t : B.ρ (T a c) v - v = s.lift 0 (T a c) := h a c ha hc
      rw [map_zero] at t
      exact sub_eq_zero.mp t
    exact (LinearEquiv.ofBijective inc bij).finrank_eq.symm
  rw [← P.finrank_range_add_finrank_ker,LinearMap.range_eq_top.mpr ontoP,finrank_top,equiv,add_comm]

include ok size hr irr in
theorem Section.sum_bound (nonzero : invisible B ≠ ⊥)
    {p q : S} (gap : Gap p q) (A : Finset S) (hp : p ∉ A) (hq : q ∉ A) :
    (∑ i ∈ A, finrank ℂ (fixed B i i)) + A.card * finrank ℂ (invisible B) ≤
      finrank ℂ (s.solutions {j | j ∉ A}) := by
  let := finite B ok size hr irr
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    simp only [Finset.mem_insert,not_or] at hp hq
    let R : Set S := {j | j ∉ A}
    let U : Set S := {j | j ≠ i}
    have e := s.disjoint ok size hr irr nonzero (R := R) (U := U)
      (fun j => or_iff_not_imp_right.mpr fun h => (not_not.mp (show ¬ j ≠ i from h)) ▸ hi)
      gap ⟨hp.2,hp.1⟩ ⟨hq.2,hq.1⟩
    have le : s.solutions R ⊔ s.solutions U ≤ s.solutions {j | j ∉ insert i A} := by
      apply sup_le
      · exact fun _ h a c ha hc => h a c (fun m => ha (Finset.mem_insert_of_mem m))
          (fun m => hc (Finset.mem_insert_of_mem m))
      exact fun _ h a c ha hc => h a c (fun m => ha (Finset.mem_insert.mpr (.inl m)))
        (fun m => hc (Finset.mem_insert.mpr (.inl m)))
    have a := Submodule.finrank_sup_add_finrank_inf_eq (s.solutions R) (s.solutions U)
    have eq : directions B U = fixed B i i := by
      ext v
      exact ⟨fun h a c ai ci _ _ => h a c ai ci,fun h a c ai ci => h a c ai ci ai ci⟩
    rw [e,finrank_bot,add_zero,s.count ok size (R := U) (i := i) (fun h => h rfl),eq] at a
    apply le_trans _ (Submodule.finrank_mono le)
    rw [a,Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    have prev := ih hp.2 hq.2
    unfold R
    omega

end CatLib.Frobenius.External.Chord.Defect
