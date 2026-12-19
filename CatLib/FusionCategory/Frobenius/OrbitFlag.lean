/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:57:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitTransfer
public import CatLib.FusionCategory.Frobenius.IndexedDenominators

/-! # Simultaneous invariant flags from the ordinary fusion rules -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped NumberField
variable {P : Ideal (integralClosure ℤ ℂ)} {E : IntermediateField ℚ ℂ}

attribute [local instance] Ideal.Quotient.field
variable {J : Type*} [Fintype J] {ρ : J → (ℂ ≃ₐ[ℚ] ℂ)} [P.IsMaximal]
local notation "κ" => ((Zbar) ⧸ P)
local notation "π" => Ideal.Quotient.mk P
variable {p : PivotalStructure C}
local notation "δ" p:arg i:arg => pivotalDimension ℂ p (SimpleClass.rep i)

open PrimeOrbit
local notation "k" => orbitIndex (B)

def conjugateDim (p : PivotalStructure C) (σ : A) (a : I) : Zbar :=
  ⟨σ (δ p a),(pivotalDimension_isIntegral ℂ p a.rep).map
    σ.toRingEquiv.toRingHom.toIntAlgHom⟩

def retained (V : Set I) (l : ℕ) (y : I) (n : ℕ) (x : I) : Set I :=
  piece C n x ∩ (V ∩ denominators y n x l)

theorem nonzero_mod (pl : (l : Zbar) ∈ P) (pr : l.Prime)
    {m : ℤ} (nz : ¬ (l : ℤ) ∣ m) : (m : κ) ≠ 0 := by
  intro e
  have mem : (m : Zbar) ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_intCast])
  have van : Vanishes P (m : ℂ) :=
    ⟨1,fun h => (Ideal.IsMaximal.isPrime inferInstance : P.IsPrime).ne_top (P.eq_top_of_isUnit_mem h isUnit_one),_,mem,by simp⟩
  have dv := Vanishes.rational (q := (m : ℚ)) (inferInstance : P.IsMaximal) pr pl (by simpa using van)
  exact nz (by simpa using dv)

theorem missing_layer (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (out : y ∉ V) (pr : l.Prime) (place : AtPlace s b l P)
    (sep : Separated (C := C) n ρ)
    (same : ∀ r, contraction P (K n) = P.comap (conjugateEmbedding (K n) (ρ r)))
    {i : I} (miss : i ∉ retained V l y n x) :
    Pi.single i 1 ∈ relationLayer P (ordinaryVectors p n x ρ) univ := by
  by_cases hi : i ∈ piece C n x
  · obtain ⟨m,nz,div⟩ : ∃ m : ℤ, ¬ (l : ℤ) ∣ m ∧
        IsIntegral ℤ ((m : ℂ) * (k x n : ℂ) * d i / b) := by
      by_cases hit : i ∈ V
      · have h : i ∉ denominators y n x l := fun t => miss ⟨hi,hit,t⟩
        obtain ⟨m,nz,div⟩ := not_not.mp h
        refine ⟨m,nz,?_⟩
        simpa only [div_mul_div_cancel₀ ((signed_weights C).nonzero y)] using
          div.mul ((test.support y).mp out)
      refine ⟨1,(Nat.prime_iff_prime_int.mp pr).not_dvd_one,?_⟩
      rw [Int.cast_one,one_mul,mul_div_assoc]
      exact (isIntegral_natCast _).mul ((test.support i).mp hit)
    let c : I → ℤ := Pi.single i m
    have h : KilledRow n x b (orient p c) := by
      unfold KilledRow
      rw [sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,hi⟩)]
      · by_cases e : δ p i = d i
        · convert div using 1
          simp [orient,c,e]
          ring
        convert div.neg using 1
        simp [orient,c,e]
        ring
      intro j _ ne
      simp [orient,c,ne]
    rw [full_layer (sep.ordinary p hs x) (ordinary_integral p n x ρ)]
    have rel := ordinary_relation p hs place sep same h
    have eq : (fun j => (c j : κ)) = (m : κ) • (Pi.single i 1 : I → κ) := by
      ext j
      by_cases e : j = i <;> simp [e,c]
    rw [eq] at rel
    simpa only [inv_smul_smul₀ (nonzero_mod place.2.1 pr nz)] using
      (reducedRelations P (ordinaryVectors p n x ρ)).smul_mem (m : κ)⁻¹ rel
  let c : I → (Zbar) := Pi.single i 1
  refine layer_iff.mpr ⟨c,fun r _ => ?_,fun j => ?_⟩
  · rw [sum_eq_single i]
    · simp [ordinaryVectors,hi]
    · intro j _ ne
      simp [c,ne]
    simp
  by_cases e : j = i <;> simp [e,c]

omit [Fintype J] [P.IsMaximal] in
theorem ratio_layer (p : PivotalStructure C) {S : Finset J} {i j : I}
    (hi : i ∈ piece C n x) (hj : j ∈ piece C n x) (t : Zbar)
    (eq : ∀ r ∈ S, ρ r (δ p i) = (t : ℂ)*ρ r (δ p j)) :
    (Pi.single i 1 : I → κ) - π t • Pi.single j 1 ∈
      relationLayer P (ordinaryVectors p n x ρ) S := by
  let c : I → (Zbar) := Pi.single i 1 - Pi.single j t
  refine layer_iff.mpr ⟨c,fun r hr => ?_,fun a => ?_⟩
  · have val (a : I) : (c a : ℂ) = (if a = i then 1 else 0) - (if a = j then (t : ℂ) else 0) := by
      simp only [c,Pi.sub_apply,Pi.single_apply]
      split_ifs <;> simp
    simp only [val,sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
    simp [ordinaryVectors,hi,hj,eq r hr]
  simp only [c,Pi.sub_apply,Pi.smul_apply,Pi.single_apply]
  split_ifs <;> simp


/-- These constraints refer only to the ordinary multiplicities, the
dimension characters, the chosen support and the prime. The same family
of subspaces works for every actor and all orders of the conjugates. -/
structure FusionFlag (p : PivotalStructure C) (V : Set I) (l : ℕ) (y : I)
    (n : ℕ) (x : I) (ρ : J → A) (L : Finset J → Submodule (κ) (I → κ)) : Prop where
  anti : Antitone L
  rank : ∀ S, finrank (κ) ((I → κ) ⧸ L S) = S.card
  missing : ∀ i ∉ retained V l y n x, Pi.single i 1 ∈ L univ
  clears : ∀ c, clearsRow p y n x c → (fun i => (c i : κ)) ∈ L univ
  ratio : ∀ S, ∀ i ∈ piece C n x, ∀ j ∈ piece C n x, ∀ t : Zbar,
    (∀ r ∈ S, ρ r (δ p i) = (t : ℂ)*ρ r (δ p j)) →
      (Pi.single i 1 : I → κ) - π t • Pi.single j 1 ∈ L S
  shift : ∀ S v, v ∈ L S → ∀ a ∈ T n, ∀ t : J,
    actRow (PrimeOrbit.product a) v - π (conjugateDim p (ρ t) a) • v ∈ L (insert t S)

theorem fusion_flag (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (out : y ∉ V) (pr : l.Prime) (place : AtPlace s b l P)
    (sep : Separated (C := C) n ρ)
    (same : ∀ r, contraction P (K n) = P.comap (conjugateEmbedding (K n) (ρ r)))
    (x : I) :
    FusionFlag p V l y n x ρ (relationLayer P (ordinaryVectors p n x ρ)) where
  anti := layer_anti
  rank := layer_rank (sep.ordinary p hs x) (ordinary_integral p n x ρ)
  missing _ := missing_layer p hs test out pr place sep same
  clears c h := by
    rw [full_layer (sep.ordinary p hs x) (ordinary_integral p n x ρ)]
    exact ordinary_relation p hs place sep same (clears_killed p hs test out h)
  ratio _ _ hi _ hj t := ratio_layer p hi hj t
  shift _ _ h a ha t := layer_shift h (PrimeOrbit.product a)
    (fun r => conjugateDim p (ρ r) a) (ordinary_eigen p ha x ρ) t


variable {L : Finset J → Submodule (integralClosure ℤ ℂ ⧸ P) (SimpleClass C → (integralClosure ℤ ℂ ⧸ P))}

omit [P.IsMaximal] in
theorem FusionFlag.mono {W : Set I} (h : FusionFlag p V l y n x ρ L) (sub : V ⊆ W) :
    FusionFlag p W l y n x ρ L where
  anti := h.anti
  rank := h.rank
  missing i out := h.missing i (fun hi => out ⟨hi.1,sub hi.2.1,hi.2.2⟩)
  clears := h.clears
  ratio := h.ratio
  shift := h.shift

/-- The same flags work simultaneously on every orbit and every
right tensor product. The source and the target may be different. -/
structure OrbitFlags (p : PivotalStructure C) (V : Set I) (l : ℕ) (y : I)
    (n : ℕ) (ρ : J → A) (R : I → Finset J → Submodule (κ) (I → κ)) : Prop where
  localFlag : ∀ x, FusionFlag p V l y n x ρ (R x)
  right : ∀ x z t S v, v ∈ R x S → actRow (rightBlock n x z) v ∈ R t S

variable {R : SimpleClass C → Finset J →
  Submodule (integralClosure ℤ ℂ ⧸ P) (SimpleClass C → (integralClosure ℤ ℂ ⧸ P))}

omit [P.IsMaximal] in
theorem OrbitFlags.mono {W : Set I} (h : OrbitFlags p V l y n ρ R) (sub : V ⊆ W) :
    OrbitFlags p W l y n ρ R :=
  ⟨fun x => (h.localFlag x).mono sub,h.right⟩

variable (P) in
def FlagTest (p : PivotalStructure C) (y : I) (V : Set I) (l : ℕ) : Prop :=
  ∀ (n m : ℕ) (ρ : Fin m → A), Separated (C := C) n ρ →
    (∀ r, contraction P (K n) = P.comap (conjugateEmbedding (K n) (ρ r))) →
    ∃ R : I → Finset (Fin m) → Submodule (κ) (I → κ),
      OrbitFlags p V l y n ρ R

theorem flag_test (p : PivotalStructure C) (hs : p.IsSpherical)
    (test : ScalarTest s V l b) (out : y ∉ V) (pr : l.Prime) (place : AtPlace s b l P) :
    FlagTest P p y V l := by
  intro n m ρ sep same
  refine ⟨fun x => relationLayer P (ordinaryVectors p n x ρ),
    fusion_flag p hs test out pr place sep same,?_⟩
  exact fun _ _ _ _ _ hv => layer_right p hs hv _ _

omit [P.IsMaximal] in
theorem FlagTest.mono {W : Set I} (h : FlagTest P p y V l) (sub : V ⊆ W) :
    FlagTest P p y W l := by
  intro n m ρ sep same
  obtain ⟨R,hR⟩ := h n m ρ sep same
  exact ⟨R,hR.mono sub⟩

theorem of_no_flags (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (exclude : ∀ l : ℕ, l.Prime → (∀ n, l ^ 2 ∣ blockSize n y) →
      ∀ (P : Ideal (Zbar)) [P.IsMaximal], (l : Zbar) ∈ P → ¬ FlagTest P p y (bad C y) l) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s y)) := by
  by_contra fail
  obtain ⟨V,l,b,sub,out,pr,test⟩ := intrinsic_scalar s fail
  obtain ⟨P,place⟩ : ∃ P, AtPlace s b l P := common_prime test pr
  have pm := place.1
  exact exclude l pr (block_square test pr sub) P place.2.1
    ((flag_test p hs test out pr place).mono sub)

theorem FusionFlag.empty (h : FusionFlag p V l y n x ρ L) : L ∅ = ⊤ := by
  have eq := (L ∅).finrank_quotient_add_finrank
  rw [h.rank,card_empty,zero_add] at eq
  exact Submodule.eq_top_of_finrank_eq eq

theorem FusionFlag.act (h : FusionFlag p V l y n x ρ L)
    {S : Finset J} {v : I → κ} (hv : v ∈ L S) (ha : a ∈ T n) :
    actRow (PrimeOrbit.product a) v ∈ L S := by
  rcases S.eq_empty_or_nonempty with e | ⟨t,ht⟩
  · rw [e,h.empty]
    trivial
  have m := h.shift S v hv a ha t
  rw [insert_eq_of_mem ht] at m
  exact ((L S).sub_mem_iff_left ((L S).smul_mem _ hv)).mp m

def shiftProduct (p : PivotalStructure C) (ρ : J → A) (w : List (I × J))
    (v : I → κ) : I → κ :=
  w.foldr (fun t r => actRow (PrimeOrbit.product t.1) r -
    π (conjugateDim p (ρ t.2) t.1) • r) v

theorem FusionFlag.product (h : FusionFlag p V l y n x ρ L)
    (w : List (I × J)) (actors : ∀ t ∈ w, t.1 ∈ T n) (v : I → κ) :
    shiftProduct p ρ w v ∈ L (w.map Prod.snd).toFinset := by
  induction w with
  | nil => rw [List.map_nil,List.toFinset_nil,h.empty]; trivial
  | cons t w ih =>
    simp only [List.map_cons,List.toFinset_cons]
    exact h.shift _ _ (ih (fun z hz => actors z (List.mem_cons_of_mem _ hz)))
      _ (actors t (List.mem_cons_self ..)) t.2

theorem FusionFlag.boundary (h : FusionFlag p V l y n x ρ L) (ha : a ∈ T n)
    {i : I} (out : i ∉ retained V l y n x) :
    (fun j => (PrimeOrbit.product a i j : κ)) ∈ L univ := by
  have m := h.act (h.missing i out) ha
  have e : actRow (PrimeOrbit.product a) (Pi.single i 1 : I → κ) =
      fun j => (PrimeOrbit.product a i j : κ) := by
    ext j
    simp [actRow,Pi.single_apply,ite_mul]
  rwa [e] at m

end CatLib.Frobenius.Tower.OrbitDegree
