/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:25:08 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Tactic

/-! # The generator presentation of the integral modular group

Write a=S and b=ST. Their common central power a²=b³ is -I. After
extracting this sign, each interior block is either -ab or -ab². These
are the two nonnegative elementary unipotents. Any nonempty product
has a positive off-diagonal entry, which detects the kernel of the
presentation.
-/

@[expose] public section
namespace CatLib.ModularGroupPresentation
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups
set_option backward.isDefEq.respectTransparency false

private def bit {H : Type*} [Monoid H] (x : H) (b : Bool) := if b then x else 1
private def block {H : Type*} [Group H] (a b : H) (j : Bool) :=
  a^2*a*(if j then b^2 else b)
private def blocks {H : Type*} [Group H] (a b : H) (w : List Bool) :=
  (w.map (block a b)).prod
private def form {H : Type*} [Group H] (a b : H) (sign : Bool) (q : Fin 3)
    (w : List Bool) (last : Bool) :=
  bit (a^2) sign * (b^q.val * (blocks a b w * bit a last))

private theorem normal_form {H : Type*} [Group H] (a b : H) (four : a^4=1) (cube : b^3=a^2)
    {g : H} (hg : g∈Subgroup.closure ({a,b} : Set H)) :
    ∃ sign q w last, g=form a b sign q w last := by
  let P (g : H) := ∃ sign q w last, g=form a b sign q w last
  have zz : a^2*a^2=1 := by rw [←pow_add]; exact four
  have comA (s) : Commute a (bit (a^2) s) := by cases s <;> simp [bit,Commute,SemiconjBy,pow_succ',mul_assoc]
  have comB (s) : Commute b (bit (a^2) s) := by cases s <;> simp [bit,←cube,Commute,SemiconjBy,pow_succ',mul_assoc]
  have toggle (s) : bit (a^2) s * a^2=bit (a^2) (!s) := by cases s <;> simp [bit,zz]
  have cancel4 (x : H) : a*(a^2*(a*x))=x := by
    calc a*(a^2*(a*x))=a^4*x := by group
         _ = x := by rw [four,one_mul]
  have cancelZ (x : H) : a^2*(a^2*x)=x := by rw [←mul_assoc,zz,one_mul]
  have cons (j : Bool) (w) : blocks a b (j::w)=block a b j*blocks a b w := rfl
  have A (g) : P g → P (a*g) := by
    rintro ⟨s,q,w,h,rfl⟩
    unfold form
    rw [←mul_assoc,(comA s).eq,mul_assoc]
    fin_cases q
    · simp only [pow_zero,one_mul]
      cases w with
      | nil =>
        cases h
        · exact ⟨s,0,[],true,by simp [form,blocks,bit]⟩
        · exact ⟨!s,0,[],false,by simp [form,blocks,bit,pow_two] at *; aesop⟩
      | cons j w =>
        refine ⟨s,if j then 2 else 1,w,h,?_⟩
        rw [cons]
        cases j <;> simp only [form,block,Bool.false_eq_true,↓reduceIte,Fin.val_one,Fin.val_two,pow_one]
        all_goals simp [mul_assoc,cancel4]
    · refine ⟨!s,0,false::w,h,?_⟩
      rw [form,cons,←toggle]
      simp only [Fin.val_zero,pow_zero,one_mul,block,Bool.false_eq_true,↓reduceIte,pow_one]
      simp [mul_assoc,cancelZ]
    · refine ⟨!s,0,true::w,h,?_⟩
      rw [form,cons,←toggle]
      simp only [Fin.val_zero,pow_zero,one_mul,block,↓reduceIte]
      simp [mul_assoc,cancelZ]
  have B (g) : P g → P (b*g) := by
    rintro ⟨s,q,w,h,rfl⟩
    unfold form
    rw [←mul_assoc,(comB s).eq,mul_assoc]
    fin_cases q
    · exact ⟨s,1,w,h,by simp [form]⟩
    · exact ⟨s,2,w,h,by simp [form,pow_two,mul_assoc]⟩
    · refine ⟨!s,0,w,h,?_⟩
      simp only [form,Fin.val_zero,pow_zero,one_mul,←toggle]
      rw [mul_assoc,←cube]; group
  have step {x} (hx : x∈({a,b}:Set H)) (g) : P g → P (x*g) := by
    rcases hx with rfl|h
    · exact A g
    · obtain rfl : x=b := Set.mem_singleton_iff.mp h
      exact B g
  apply Subgroup.closure_induction_left (p:=fun g _ => P g)
    (show P 1 from ⟨false,0,[],false,by simp [form,blocks,bit]⟩)
    (fun x hx g _ => step hx g) _ hg
  intro x hx y _ hy
  have finite : x^12=1 := by
    rcases hx with rfl|h
    · rw [show 12=4*3 by decide,pow_mul,four,one_pow]
    · obtain rfl : x=b := Set.mem_singleton_iff.mp h
      rw [show 12=3*4 by decide,pow_mul,cube,←pow_mul,show 2*4=4*2 by decide,pow_mul,four,one_pow]
  have iter (k : ℕ) : P (x^k*y) := by
    induction k with
    | zero => simpa using hy
    | succ k ih => simpa only [pow_succ',mul_assoc] using step hx _ ih
  have inv : x^11=x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [←pow_succ]; exact finite)
  simpa [inv] using iter 11

private abbrev R := S*T
private abbrev Γ := SL(2,ℤ)
private def mat (g : Γ) : Matrix (Fin 2) (Fin 2) ℤ := g

private theorem nonnegative_blocks (w : List Bool) :
    let M := mat (blocks S R w)
    (∀ i j,0≤M i j) ∧ 1≤M 0 0 ∧ 1≤M 1 1 ∧ (w≠[] → 0<M 0 1 ∨ 0<M 1 0) := by
  induction w with
  | nil => dsimp; decide
  | cons j w ih =>
    let M := mat (blocks S R w)
    have h (i k) : 0≤M i k := ih.1 i k
    have d := ih.2.1
    have e := ih.2.2.1
    change 1≤M 0 0 at d
    change 1≤M 1 1 at e
    have step : mat (blocks S R (j::w)) = (if j then !![1,0;1,1] else !![1,1;0,1])*M := by
      change mat (block S R j * blocks S R w) = _
      change mat (block S R j) * M=_
      congr 1
      cases j <;> decide
    rw [step]
    have h01 := h 0 1
    have h10 := h 1 0
    cases j <;> constructor
    all_goals first
      | intro i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> omega
      | simp [Matrix.mul_apply,Fin.sum_univ_two]; omega

private theorem identity_form {s q w h} (eq : form S R s q w h=1) :
    s=false ∧ q=0 ∧ w=[] ∧ h=false := by
  let K := (bit (S^2) s * R^q.val)⁻¹ * (bit S h)⁻¹
  have mid : blocks S R w=K := by
    unfold form at eq
    dsimp only [K]
    calc
      _ = (bit (S^2) s * R^q.val)⁻¹ * (bit (S^2) s * (R^q.val * (blocks S R w * bit S h))) * (bit S h)⁻¹ := by group
      _ = _ := by rw [eq,mul_one]
  have pos := nonnegative_blocks w
  have cond : ∀ i j,0≤mat K i j := mid ▸ pos.1
  have cases_ok : ∀ (s : Bool) (q : Fin 3) (h : Bool),
      (∀ i j,0≤mat ((bit (S^2) s * R^q.val)⁻¹ * (bit S h)⁻¹) i j) →
        s=false ∧ q=0 ∧ h=false := by
    intro x y z; cases x <;> fin_cases y <;> cases z <;> decide
  obtain ⟨rfl,rfl,rfl⟩ := cases_ok s q h cond
  have one : blocks S R w=1 := by simpa [form,bit] using eq
  refine ⟨rfl,rfl,?_,rfl⟩
  by_contra ne
  have off := pos.2.2.2 ne
  rw [one] at off
  norm_num [mat,Matrix.one_apply] at off

/-- Operators satisfying the two defining relations of the modular group
extend to a representation of SL₂(ℤ). -/
theorem exists_hom {H : Type*} [Group H] (s t : H) (four : s^4=1) (cube : (s*t)^3=s^2) :
    ∃ ρ : SL(2,ℤ) →* H, ρ S=s ∧ ρ T=t := by
  let a : Γ × H := (S,s)
  let b : Γ × H := (R,s*t)
  let G := Subgroup.closure ({a,b} : Set (Γ × H))
  let π : G →* Γ := (MonoidHom.fst Γ H).comp G.subtype
  have ha : a∈G := Subgroup.subset_closure (Set.mem_insert a _)
  have hb : b∈G := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have xa : π ⟨a,ha⟩=S := rfl
  have xb : π ⟨b,hb⟩=S*T := rfl
  have onto : Function.Surjective π := by
    apply MonoidHom.range_eq_top.mp
    rw [eq_top_iff,←SpecialLinearGroup.SL2Z_generators,Subgroup.closure_le]
    intro x hx
    rcases hx with rfl|h
    · exact ⟨_,xa⟩
    · obtain rfl : x=T := Set.mem_singleton_iff.mp h
      exact ⟨(⟨a,ha⟩:G)⁻¹*⟨b,hb⟩,by rw [map_mul,map_inv,xa,xb,inv_mul_cancel_left]⟩
  have af : a^4=1 := Prod.ext (by decide : S^4=1) four
  have bc : b^3=a^2 := Prod.ext (by decide : R^3=S^2) cube
  have proj (s' q w l) : (form a b s' q w l).1=form S R s' q w l := by
    have f : ∀ k : List Bool, (blocks a b k).1=blocks S R k := by
      intro k; induction k with
      | nil => rfl
      | cons j k ih => cases j <;> simpa [blocks,block,bit,a,b] using ih
    simp [form,bit,apply_ite Prod.fst,f,a,b]
  have inj : Function.Injective π := by
    apply (injective_iff_map_eq_one π).mpr
    rintro ⟨g,hg⟩ he
    obtain ⟨k,q,w,l,h⟩ := normal_form a b af bc hg
    obtain ⟨rfl,rfl,rfl,rfl⟩ := identity_form ((proj k q w l).symm.trans ((congrArg Prod.fst h).symm.trans he))
    apply Subtype.ext
    simpa [form,bit,blocks] using h
  let e := MulEquiv.ofBijective π ⟨inj,onto⟩
  let ρ : Γ →* H := ((MonoidHom.snd Γ H).comp G.subtype).comp e.symm.toMonoidHom
  have atGraph (g : G) : ρ (π g)=g.val.2 := by change (e.symm (e g)).val.2=_; rw [e.symm_apply_apply]
  have x := atGraph ⟨a,ha⟩
  have y := atGraph ⟨b,hb⟩
  change ρ S=s at x
  change ρ (S*T)=s*t at y
  rw [map_mul,x] at y
  exact ⟨ρ,x,mul_left_cancel y⟩

/-- A homomorphism from the modular group is determined by its two generators. -/
theorem hom_ext {H : Type*} [Monoid H] {ρ τ : SL(2, ℤ) →* H}
    (hs : ρ S = τ S) (ht : ρ T = τ T) : ρ = τ := by
  refine MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators ?_
  rintro g (rfl | rfl)
  · exact hs
  · exact ht

/-- The two generator relations characterize homomorphisms out of SL₂(ℤ) uniquely. -/
theorem existsUnique_hom {H : Type*} [Group H] (s t : H)
    (four : s ^ 4 = 1) (cube : (s * t) ^ 3 = s ^ 2) :
    ∃! ρ : SL(2,ℤ) →* H, ρ S = s ∧ ρ T = t := by
  obtain ⟨ρ, hS, hT⟩ := exists_hom s t four cube
  exact ⟨ρ, ⟨hS, hT⟩, fun τ hτ => hom_ext (hτ.1.trans hS.symm) (hτ.2.trans hT.symm)⟩

/-- The relations on the standard generators hold in every representation. -/
theorem map_relations {H : Type*} [Monoid H] (f : SL(2, ℤ) →* H) :
    (f S * f T) ^ 3 = f S ^ 2 ∧ f S ^ 4 = 1 := by
  rw [← map_mul, ← map_pow, ← map_pow, ← map_pow,
    show (S * T) ^ 3 = S ^ 2 by decide, show S ^ 4 = 1 by decide, map_one]
  exact ⟨rfl, rfl⟩

section
variable {H : Type*} [Group H] (s t : H) (cube : (s * t) ^ 3 = s ^ 2) (four : s ^ 4 = 1)

/-- The homomorphism specified by the images of the standard generators. -/
noncomputable def lift : SL(2, ℤ) →* H := (exists_hom s t four cube).choose

@[simp] theorem lift_S : lift s t cube four S = s := (exists_hom s t four cube).choose_spec.1
@[simp] theorem lift_T : lift s t cube four T = t := (exists_hom s t four cube).choose_spec.2

/-- A word in the upper and lower elementary generators, evaluated at `s, t`. -/
def word (w : List Bool) : H :=
  (w.map fun b => if b then t * s * t else t).prod

include four in
private theorem blocks_eq_word (w : List Bool) : blocks s (s * t) w = word s t w := by
  have e : s ^ 2 * s * (s * t) = t := by
    rw [← mul_assoc, ← pow_succ, ← pow_succ, four, one_mul]
  have f : block s (s * t) = fun b => if b then t * s * t else t := by
    funext b
    cases b
    · exact e
    · change s ^ 2 * s * (s * t) ^ 2 = t * s * t
      rw [pow_two (s * t), ← mul_assoc, e, mul_assoc]
  rw [blocks, f, word]

include four cube in
/-- Normal form in any group generated by a pair satisfying the modular relations.
The middle word uses only positive elementary generators. -/
theorem exists_normal_form {g : H} (hg : g ∈ Subgroup.closure ({s, t} : Set H)) :
    ∃ (c : H) (a : ℕ) (w : List Bool) (b : ℕ), (c = 1 ∨ c = s ^ 2) ∧
      a < 3 ∧ b < 2 ∧ g = c * (s * t) ^ a * word s t w * s ^ b := by
  have hs : s ∈ Subgroup.closure ({s, s * t} : Set H) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have ht : t ∈ Subgroup.closure ({s, s * t} : Set H) := by
    have h : s * t ∈ Subgroup.closure ({s, s * t} : Set H) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    simpa using mul_mem (inv_mem hs) h
  have le : Subgroup.closure ({s, t} : Set H) ≤ Subgroup.closure ({s, s * t} : Set H) :=
    by rw [Subgroup.closure_le]; exact Set.insert_subset hs (Set.singleton_subset_iff.mpr ht)
  obtain ⟨sign, a, w, last, rfl⟩ := normal_form s (s * t) four cube (le hg)
  refine ⟨bit (s ^ 2) sign, a.val, w, if last then 1 else 0, ?_, a.isLt, ?_, ?_⟩
  · cases sign <;> simp [bit]
  · split <;> decide
  · cases last <;> simp [form, bit, blocks_eq_word s t four, mul_assoc]

end

/-- The elementary generators give words with nonnegative matrix entries.
Every nonempty word has a strictly positive off-diagonal entry. -/
theorem word_entries (w : List Bool) :
    let M := ((word S T w : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
    (∀ i j, 0 ≤ M i j) ∧ 1 ≤ M 0 0 ∧ 1 ≤ M 1 1 ∧
      (w ≠ [] → 0 < M 0 1 ∨ 0 < M 1 0) := by
  rw [← blocks_eq_word S T (by decide)]
  exact nonnegative_blocks w

end CatLib.ModularGroupPresentation
