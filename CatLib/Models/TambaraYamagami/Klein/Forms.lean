/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:03:00 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Bicharacter
public import CatLib.Models.TambaraYamagami.CyclicParameters
public import CatLib.Classification.Modular.Pointed.Tables

/-! # The two nondegenerate symmetric forms on the Klein four-group

Over the field with two elements, a symmetric two-by-two matrix has
three independent entries. Four matrices are nonsingular. One is
alternating and the others are all carried to the dot product by a
change of basis. We exhibit all changes of basis used below. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Klein
open IsSymmetricBicharacter
open _root_.TambaraYamagami (signChar signChar_one signChar_eq_one_iff)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

abbrev K := ZMod 2 × ZMod 2

def e₁ : K := (1,0)
def e₂ : K := (0,1)

theorem exponent (a : K) : a+a=0 := by
  exact (sq (Multiplicative.ofAdd a)).symm.trans
    (LowRankPointed.Klein.square (Multiplicative.ofAdd a))

/-- Use the same six automorphisms as the pointed metric tables, in
the order identity, swap, two shears, and the two rotations. -/
def change (j : Fin 6) : K ≃+ K :=
  AddEquiv.toMultiplicative.symm
    (LowRankPointed.Shape.kleinFour.aut (show Fin 6 from ![0,2,1,5,3,4] j))

def changeBasis (j : Fin 6) (x : K) : K := change j x

theorem change_laws :
    ∀ j, (∀ a b, changeBasis j (a+b) = changeBasis j a + changeBasis j b) ∧
      ∀ a b, changeBasis j a = changeBasis j b → a=b :=
  fun j => ⟨map_add (change j),fun _ _ h => (change j).injective h⟩

/-- The alternating form and the nonalternating form. -/
inductive Form | hyperbolic | diagonal
  deriving DecidableEq,Fintype

/-- A general symmetric bilinear matrix over the two-element field. -/
def matrix (a b d : ZMod 2) (x y : K) : ZMod 2 :=
  a*x.1*y.1 + b*(x.1*y.2+x.2*y.1) + d*x.2*y.2

def Form.matrix : Form → K → K → ZMod 2
  | .hyperbolic => Klein.matrix 0 1 0
  | .diagonal => Klein.matrix 1 0 1

private theorem matrix_laws (a b d : ZMod 2) :
    (∀ x y z, matrix a b d (x+y) z = matrix a b d x z + matrix a b d y z) ∧
      (∀ x y z, matrix a b d x (y+z) = matrix a b d x y + matrix a b d x z) ∧
        ∀ x y, matrix a b d x y = matrix a b d y x := by
  refine ⟨fun x y z => ?_,fun x y z => ?_,fun x y => ?_⟩ <;>
    simp only [matrix,Prod.fst_add,Prod.snd_add] <;> ring

/-- The additive character sends entries in the two-element field to signs. -/
def signs (b : K → K → ZMod 2) (x y : K) := signChar ℂ (b x y)

instance (a b d : ZMod 2) : IsSymmetricBicharacter (signs (matrix a b d)) where
  map_add_left x y z := by simp only [signs,(matrix_laws a b d).1,AddChar.map_add_eq_mul]
  map_add_right x y z := by simp only [signs,(matrix_laws a b d).2.1,AddChar.map_add_eq_mul]
  symm x y := congrArg _ ((matrix_laws a b d).2.2 x y)

def Form.pairing (f : Form) := signs f.matrix

instance (f : Form) : IsNondegenerateBicharacter f.pairing where
  toIsSymmetricBicharacter := by cases f <;> unfold Form.pairing Form.matrix <;> infer_instance
  eq_zero_of_forall_eq_one x h := by
    have ok : ∀ g : Form, ∀ a, (∀ b, g.matrix a b = 0) → a=0 := by decide +kernel
    exact ok f x (fun b => (signChar_eq_one_iff (k:=ℂ) (by norm_num) _).mp (h b))

theorem Form.alternating (f : Form) : (∀ x, f.pairing x x = 1) ↔ f = .hyperbolic := by
  simp only [Form.pairing,signs,signChar_eq_one_iff (k:=ℂ) (by norm_num)]
  revert f
  decide +kernel

/-- Alternation is invariant under isometry. -/
theorem Form.eq_of_isometry {f g : Form} (u : K ≃+ K)
    (h : ∀ x y, g.pairing (u x) (u y) = f.pairing x y) : f = g := by
  have w : (f = .hyperbolic) ↔ (g = .hyperbolic) := by
    rw [← f.alternating,← g.alternating]
    exact ⟨fun h₁ => u.surjective.forall.mpr (fun x => (h x x).trans (h₁ x)),
      fun h₂ x => (h x x).symm.trans (h₂ _)⟩
  cases f <;> cases g <;> simp_all

private theorem entry (χ : K → K → ℂˣ) [IsSymmetricBicharacter χ] (x y : K) :
    ∃ a, signChar ℂ a = χ x y := by
  have e : (χ x y : ℂ) ^ 2 = 1 := by
    rw [pow_two,← Units.val_mul,← map_add_left (χ:=χ),exponent,map_zero_left (χ:=χ),Units.val_one]
  rcases sq_eq_one_iff.mp e with h | h
  · exact ⟨0,Units.ext (by simp [h])⟩
  · exact ⟨1,Units.ext (by simp [signChar_one,h])⟩

private theorem gen_ext {χ ψ : K → K → ℂˣ} [IsSymmetricBicharacter χ] [IsSymmetricBicharacter ψ]
    (x : K) (h : χ x e₁ = ψ x e₁) (t : χ x e₂ = ψ x e₂) (y : K) : χ x y = ψ x y := by
  have elem : ∀ a : K, a = 0 ∨ a = e₁ ∨ a = e₂ ∨ a = e₁+e₂ := by decide
  rcases elem y with rfl|rfl|rfl|rfl
  · rw [map_zero_right (χ:=χ),map_zero_right (χ:=ψ)]
  · exact h
  · exact t
  · rw [map_add_right (χ:=χ),map_add_right (χ:=ψ),h,t]

private theorem of_entries (χ : K → K → ℂˣ) [IsSymmetricBicharacter χ] :
    ∃ a b d, χ = signs (matrix a b d) := by
  obtain ⟨a,e⟩ := entry χ e₁ e₁
  obtain ⟨b,w⟩ := entry χ e₁ e₂
  obtain ⟨d,t⟩ := entry χ e₂ e₂
  let ψ := signs (matrix a b d)
  have u : χ e₁ e₁ = ψ e₁ e₁ := by simp [ψ,signs,matrix,e₁] at e ⊢; exact e.symm
  have v : χ e₁ e₂ = ψ e₁ e₂ := by simp [ψ,signs,matrix,e₁,e₂] at w ⊢; exact w.symm
  have r : χ e₂ e₁ = ψ e₂ e₁ := by
    rw [IsSymmetricBicharacter.symm (χ:=χ),IsSymmetricBicharacter.symm (χ:=ψ),v]
  have s : χ e₂ e₂ = ψ e₂ e₂ := by simp [ψ,signs,matrix,e₂] at t ⊢; exact t.symm
  refine ⟨a,b,d,?_⟩
  change χ = ψ
  funext x y
  apply gen_ext x
  · rw [IsSymmetricBicharacter.symm (χ:=χ),IsSymmetricBicharacter.symm (χ:=ψ)]
    exact gen_ext e₁ u v x
  · rw [IsSymmetricBicharacter.symm (χ:=χ),IsSymmetricBicharacter.symm (χ:=ψ)]
    exact gen_ext e₂ r s x

private theorem finite_reduction :
    ∀ a b d, (∀ x, (∀ y, matrix a b d x y = 0) → x = 0) →
      ∃ f : Form, ∃ j, ∀ x y, f.matrix (changeBasis j x) (changeBasis j y) = matrix a b d x y := by
  decide +kernel

theorem form_of_pairing (χ : K → K → ℂˣ) [IsNondegenerateBicharacter χ] :
    ∃ f : Form, ∃ u : K ≃+ K, ∀ x y, f.pairing (u x) (u y) = χ x y := by
  obtain ⟨a,b,d,h⟩ := of_entries χ
  have nd (x : K) (z : ∀ y, matrix a b d x y = 0) : x = 0 := by
    apply IsNondegenerateBicharacter.eq_zero_of_forall_eq_one (χ:=χ)
    intro y
    rw [h,signs,z,AddChar.map_zero_eq_one]
  obtain ⟨f,j,ok⟩ := finite_reduction a b d nd
  exact ⟨f,change j,fun x y => (congrArg (signChar ℂ) (ok x y)).trans
    (congrFun (congrFun h x) y).symm⟩

end CatLib.TambaraYamagami.Klein
