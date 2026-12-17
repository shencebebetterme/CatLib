/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:48:59 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FixedField
public import CatLib.Classification.RankFour.FixedQuotient

/-! # Ordinary and signed quotient presentations of a fixed invertible -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory SelfDualSphericalization FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace FixedQuotient

/-- The rank-four table, before passing to the quotient by the invertible sign. -/
def tensor (P : FixedQuotient) (s : ℤ) : SignedTensor := selfDualTable 0 0 0 s 0 s P.a P.b P.c P.d

/-- The six coefficients involving the sign generator determine a fixed
quotient presentation. The quadratic relation follows from associativity. -/
theorem of_associative {t : Parameters} {s : ℤ} (sign : s=1 ∨ s= -1)
    (assoc : Associative t.tensor) (a : t.a=0) (b : t.b=0) (c : t.c=0) (d : t.d=s)
    (e : t.e=0) (f : t.f=s) : ∃ P : FixedQuotient, t.tensor = P.tensor s := by
  have eq := assoc 2 2 3 3
  simp [Parameters.tensor,selfDualTable,Matrix.cons_val,Fin.sum_univ_four,a,b,c,d,e,f] at eq
  have sq : s*s=1 := by rcases sign with rfl | rfl <;> decide
  refine ⟨⟨t.g,t.h,t.i,t.j,by linear_combination -eq+sq⟩,?_⟩
  simp only [Parameters.tensor,tensor,a,b,c,d,e,f]

theorem character_of_tensor (P : FixedQuotient) {s : ℤ} (sign : s=1 ∨ s= -1)
    {v : Fin 4 → ℂ} (unit : v 0=1) (gen : v 1=(s:ℂ))
    (prod : ∀ i j, v i*v j=∑ k, (P.tensor s i j k:ℂ)*v k) : P.Character (v 2) (v 3) := by
  have x := prod 2 2
  have y := prod 2 3
  have z := prod 3 3
  rcases sign with rfl|rfl <;>
    simp [tensor,selfDualTable,Matrix.cons_val,Fin.sum_univ_four,unit,gen] at x y z <;>
    exact ⟨by linear_combination x,by linear_combination y,by linear_combination z⟩

theorem Character.tensor_product (P : FixedQuotient) {s : ℤ} (sign : s=1 ∨ s= -1)
    {x y : ℂ} (h : P.Character x y) (i j : Fin 4) :
    let v : Fin 4 → ℂ := ![1,(s:ℂ),x,y]
    v i*v j = ∑ k, (P.tensor s i j k:ℂ)*v k := by
  intro v
  rcases sign with rfl|rfl <;> fin_cases i <;> fin_cases j <;>
    simp [v,tensor,selfDualTable,Fin.sum_univ_four,Matrix.cons_val] <;>
    first | linear_combination h.xx | linear_combination h.xy | linear_combination h.yy

end FixedQuotient

open scoped CatLib.SelfDualSphericalization.Cover
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- In a putative nonspherical category both tables have the four-parameter
fixed-invertible form, including the quadratic associativity relation. -/
theorem nonspherical_fixed_tables (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (inv : IsTensorInvertible (e 1).rep) (hs : ¬ AdmitsSphericalStructure C) :
    ∃ (s : ℤ) (S O : FixedQuotient), (s=1 ∨ s= -1) ∧ positiveLiftDimension sd (e 1)=(s:ℂ) ∧
      signedTensor sd e = S.tensor s ∧ ordinaryTensor e = O.tensor 1 := by
  let n := Parameters.read (ordinaryTensor e)
  let t := Parameters.read (signedTensor sd e)
  have row := fixed_action_of_nonspherical sd e hu inv hs
  have neq : n.tensor = ordinaryTensor e := read_ordinaryTensor sd e hu
  have teq : t.tensor = signedTensor sd e := read_signedTensor sd e hu
  have nr (i j : Fin 4) : n.tensor 1 i j = if j = fixedAction i then 1 else 0 := by
    rw [neq]; change (categoryTable ℂ e 1 i j:ℤ) = _
    rw [row]; split <;> rfl
  obtain ⟨s,sign,dim,a,b,c,d,f,g⟩ := fixed_signed_normal_form sd e hu row
  obtain ⟨S,hS⟩ := FixedQuotient.of_associative sign (teq ▸ signedTensor_associative sd e) a b c d f g
  obtain ⟨O,hO⟩ := FixedQuotient.of_associative (s := 1) (Or.inl rfl) (neq ▸ ordinaryTensor_associative e)
    (nr 1 1) (nr 1 2) (nr 1 3) (nr 2 2) (nr 2 3) (nr 3 3)
  refine ⟨s,S,O,sign,?_,teq.symm.trans hS,neq.symm.trans hO⟩
  change quantumDimension ℂ (lift sd (e 1).rep).1.hom = _
  rw [← (dimensionCharacters sd).signed_eq,dim]
  norm_cast

end CatLib.RankFour
