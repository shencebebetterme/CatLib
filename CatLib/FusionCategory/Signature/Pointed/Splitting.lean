/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:41:34 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Pointed.OddCharge
public import CatLib.FusionCategory.Grading.HallExistence
public import CatLib.FusionCategory.SuperWitt.PointedComplement
public import CatLib.FusionCategory.Witt.WeakGeneration

/-! # Splitting pointed Witt classes into factors of coprime orders -/

@[expose] public section
noncomputable section
namespace CatLib.Signature.Pointed
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false


open ClosedSimpleClasses
attribute [local instance] ClosedSimpleClasses.fusionCategory

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- A pointed nondegenerate representative of the prescribed FP dimension. -/
def Presents (x : WittGroup k) (n : ℕ) : Prop :=
  ∃ X : Model k, classOf X = x ∧ IsPointedTensorCategory (C:=X.C) ∧
    fusionGlobalFPDim (C:=X.C) k = n

variable {x y : WittGroup k} {m n : ℕ}

theorem product_pointed {X Y U : Model k} (t : Product X Y U)
    (p : IsPointedTensorCategory (C:=X.C)) (q : IsPointedTensorCategory (C:=Y.C)) :
    IsPointedTensorCategory (C:=U.C) := by
  let := SimpleClass.fintype k X.C
  let := SimpleClass.fintype k Y.C
  let := SimpleClass.fintype k U.C
  apply (pointed_iff_globalFPDim_eq_rank k).mpr
  rw [← t.globalFPDim,(pointed_iff_globalFPDim_eq_rank k).mp p,
    (pointed_iff_globalFPDim_eq_rank k).mp q,← Fintype.card_congr t.simplePairs.1,
    Fintype.card_prod,Nat.cast_mul]

omit [CharZero k] in
theorem pointed_one {V : Model k} (d : fusionGlobalFPDim (C:=V.C) k = 1) :
    IsPointedTensorCategory (C:=V.C) := by
  let := SimpleClass.fintype k V.C
  let : Nonempty (SimpleClass V.C) := ⟨fusionUnitClass k⟩
  apply (pointed_iff_globalFPDim_eq_rank k).mpr
  exact le_antisymm (by rw [d]; exact_mod_cast (Fintype.card_pos (α:=SimpleClass V.C))) (rank_le_globalFPDim k)

theorem Presents.add (a : Presents x m) (b : Presents y n) : Presents (x+y) (m*n) := by
  obtain ⟨X,rfl,p,d⟩ := a
  obtain ⟨Y,rfl,q,e⟩ := b
  let U := X.tensor Y
  let t := X.tensorProduct Y
  refine ⟨U,t.add.symm,?_,by rw [← t.globalFPDim,d,e,Nat.cast_mul]⟩
  exact product_pointed t p q

theorem Presents.neg (a : Presents x m) : Presents (-x) m := by
  obtain ⟨X,rfl,p,d⟩ := a
  exact ⟨X.reverse,reverse_class X,p,d⟩

theorem presents_zero : Presents (0 : WittGroup k) 1 := by
  suffices ∀ V : Model k, classOf V = 0 → fusionGlobalFPDim (C:=V.C) k = 1 → Presents 0 1 from
    this (vec k) vec_zero (FiniteVectorSpaces.fusionGlobalFPDim_eq_one k)
  intro V e d
  exact ⟨V,e,pointed_one (V:=V) d,by rw [d,Nat.cast_one]⟩

theorem Presents.nsmul (h : Presents x m) (a : ℕ) : Presents (a • x) (m^a) := by
  induction a with
  | zero => simpa using (presents_zero (k := k))
  | succ a ih =>
    rw [succ_nsmul,pow_succ]
    exact ih.add h

theorem presents_iff : x ∈ pointedSubgroup k ↔ ∃ n, Presents x n := by
  constructor
  · intro a
    induction a using AddSubgroup.closure_induction with
    | mem u h =>
      obtain ⟨X,p,rfl⟩ := h
      let := SimpleClass.fintype k X.C
      exact ⟨_,X,rfl,p,(pointed_iff_globalFPDim_eq_rank k).mp p⟩
    | zero => exact ⟨_,presents_zero⟩
    | add _ _ _ _ a b =>
      obtain ⟨_,h⟩ := a
      obtain ⟨_,t⟩ := b
      exact ⟨_,h.add t⟩
    | neg _ _ a =>
      obtain ⟨_,h⟩ := a
      exact ⟨_,h.neg⟩
  rintro ⟨n,X,rfl,p,_⟩
  exact pointed_mem (X:=X) p

theorem Presents.pos (a : Presents x m) : 0 < m := by
  obtain ⟨X,_,p,d⟩ := a
  let := SimpleClass.fintype k X.C
  let : Nonempty (SimpleClass X.C) := ⟨fusionUnitClass k⟩
  rw [(pointed_iff_globalFPDim_eq_rank k).mp p] at d
  rw [← Nat.cast_injective (R:=ℝ) d]
  exact Fintype.card_pos

/-- Keep the two braided embeddings, so that invariants of objects in
either Hall factor can be compared with those in the original category. -/
theorem split_product {X : Model k} (p : IsPointedTensorCategory (C := X.C))
    (d : fusionGlobalFPDim (C := X.C) k = ((m*n : ℕ) : ℝ)) (cop : m.Coprime n) :
    ∃ Y Z : Model k, Nonempty (Product Y Z X) ∧
      IsPointedTensorCategory (C := Y.C) ∧ IsPointedTensorCategory (C := Z.C) ∧
      fusionGlobalFPDim (C := Y.C) k = m ∧ fusionGlobalFPDim (C := Z.C) k = n := by
  let := SimpleClass.fintype k X.C
  have nil := nilpotent_of_pointed k p
  have tot : (⊤ : ClosedSimpleClasses k X.C).natOrder = m*n :=
    Nat.cast_injective (R:=ℝ) (by rw [natOrder_cast nil,fpDim_top,d])
  obtain ⟨S,_,s⟩ := hall_existence.{u+1,u,u} nil m n cop tot
  have t : S.centralizer.natOrder = n := by
    apply Nat.eq_of_mul_eq_mul_left (natOrder_pos nil S)
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_mul,Nat.cast_mul,natOrder_cast nil,natOrder_cast nil,
      S.fpDim_mul_centralizer_of_ambient_nondegenerate X.nd,d,Nat.cast_mul,← natOrder_cast nil S,s]
  have nd : IsMugerNondegenerate S.Category :=
    S.nondegenerate_iff_inf_centralizer.mpr (inf_of_coprime nil _ _ (by rw [s,t]; exact cop))
  let Y := ofCategory k S.Category nd
  let Z := ofCategory k S.centralizer.Category ((S.nondegenerate_centralizer_iff nd).mpr X.nd)
  let prod : Product Y Z X := {
    F := S.property.ι
    G := S.centralizer.property.ι
    ff := S.property.fullyFaithfulι
    gg := S.centralizer.property.fullyFaithfulι
    centralizer := by
      intro W
      have eq : S.centralizer.property W ↔ ∀ V : S.Category, Centralizes V.obj W := by
        rw [ClosedSimpleClasses.centralizer,centralizerClasses_property]
        exact ⟨fun h V => (h V.obj V.property).symm,fun h V hv => (h ⟨V,hv⟩).symm⟩
      change S.centralizer.property.ι.essImage W ↔ ∀ V : S.Category, Centralizes V.obj W
      rw [← eq]
      exact ⟨fun ⟨V,⟨e⟩⟩ => S.centralizer.property.prop_of_iso e V.property,
        fun h => ⟨⟨W,h⟩,⟨Iso.refl _⟩⟩⟩ }
  refine ⟨Y,Z,⟨prod⟩,SuperCenter.pointed_subcategory p S,
    SuperCenter.pointed_subcategory p S.centralizer,?_,?_⟩
  · exact (natOrder_cast nil S).symm.trans (congrArg Nat.cast s)
  · exact (natOrder_cast nil S.centralizer).symm.trans (congrArg Nat.cast t)

theorem Presents.split (a : Presents x (m*n)) (cop : m.Coprime n) :
    ∃ y z, Presents y m ∧ Presents z n ∧ x = y+z := by
  obtain ⟨X,rfl,p,d⟩ := a
  obtain ⟨Y,Z,⟨prod⟩,q,r,e,f⟩ := split_product (X:=X) p d cop
  exact ⟨_,_,⟨Y,rfl,q,e⟩,⟨Z,rfl,r,f⟩,prod.add.symm⟩

/-- Coprime orders of pointed representatives force a class to vanish. -/
theorem Presents.eq_zero_of_coprime (a : Presents x m) (b : Presents x n)
    (cop : m.Coprime n) : x = 0 := by
  obtain ⟨X,e,p,d⟩ := a
  obtain ⟨Y,f,q,c⟩ := b
  obtain ⟨U,r,u,i⟩ := exists_anisotropic_reduction X
  obtain ⟨V,s,v,j⟩ := exists_anisotropic_reduction Y
  obtain ⟨E⟩ := anisotropic_unique (i.symm.trans (e.trans (f.symm.trans j))) u v
  let := SimpleClass.fintype k X.C
  let := SimpleClass.fintype k Y.C
  let := SimpleClass.fintype k U.C
  have ip := integral_of_pointed k p
  obtain ⟨t,_,g⟩ := (r.integral ip).globalFPDim_nat
  obtain ⟨b,h⟩ := r.dimension_factor ip
  obtain ⟨l,z⟩ := s.dimension_factor (integral_of_pointed k q)
  rw [d,g] at h
  rw [c,← fusionGlobalFPDim_equivalence k E.equiv,g] at z
  have one : t = 1 := Nat.eq_one_of_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd
    (show t ∣ m from ⟨b^2,by exact_mod_cast h⟩) (show t ∣ n from ⟨l^2,by exact_mod_cast z⟩))
  rw [one,Nat.cast_one] at g
  exact e.symm.trans (i.trans (zero_of_units U
    ((fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits k).mp g)))

/-- Induction on the prime-power Hall factors. The prime step may use
all pointed representatives of order strictly smaller than the prime. -/
theorem Presents.induction_on_primes {S : AddSubgroup (WittGroup k)}
    (h : Presents x n)
    (step : ∀ p : Nat.Primes, (∀ d < p.val, ∀ {y}, Presents y d → y ∈ S) →
      ∀ i : ℕ, ∀ {y}, Presents y (p.val ^ i) → y ∈ S) :
    x ∈ S := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have pos := h.pos
    by_cases unit : n = 1
    · subst n
      rw [h.eq_zero_of_coprime h (by decide)]
      exact S.zero_mem
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd unit
    let m := ordProj[p] n
    let d := ordCompl[p] n
    have eq : m*d = n := Nat.ordProj_mul_ordCompl_eq_self ..
    have gt : 1 < m := hp.one_lt.trans_le (Nat.le_of_dvd (pow_pos hp.pos _)
      (Nat.dvd_ordProj_of_dvd pos.ne' hp dv))
    have small : d < n := by
      have pd : 0 < d := Nat.pos_of_mul_pos_left (eq.symm ▸ pos : 0 < m*d)
      exact (lt_mul_of_one_lt_left pd gt).trans_eq eq
    have cop : Nat.Coprime m d := (Nat.coprime_ordCompl hp pos.ne').pow_left _
    obtain ⟨y,z,g,f,rfl⟩ := (show Presents x (m*d) by rwa [eq]).split cop
    exact S.add_mem (step ⟨p,hp⟩ (fun l lt => ih l (lt.trans_le (Nat.le_of_dvd pos dv)))
      (n.factorization p) g) (ih d small f)

end CatLib.Signature.Pointed
