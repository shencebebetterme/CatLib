/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:56:02 +08:00
-/
module

public import CatLib.GroupTheory.PicardCokernel

/-! # Testing Proposition 5.18 on a split plane of order nine

Use the pointed crossed module of §5.4. The first factor carries a metric
form and the second factor is its Tannakian radical. The restriction out
of the cokernel is injective, while Hom(G/R,R) is nontrivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovNikshych
open AbelianThreeCocycle PointedPicard
open scoped Classical

abbrev V := Multiplicative (ZMod 3)
abbrev G := V × V

variable {k : Type*} [Field k] (D : V ≃* (V →* kˣ))

def lineForm : quadraticForms V kˣ := diagonal V kˣ (ofBicharacter D.toMonoidHom)

theorem symmetric (x y : V) : D x y = D y x := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := V)
  obtain ⟨u,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  obtain ⟨v,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
  simp only [map_zpow,MonoidHom.zpow_apply,← zpow_mul,mul_comm u v]

theorem polar_line (x : V) : bilinear (lineForm D) x = D (x*x) := by
  apply MonoidHom.ext
  intro y
  change D (x*y) (x*y) / (D x x * D y y) = D (x*x) y
  simp only [map_mul,MonoidHom.mul_apply,symmetric D y x]
  apply Additive.ofMul.injective
  simp only [ofMul_div,ofMul_mul]
  abel

theorem nondegenerate : Function.Injective (bilinear (lineForm D)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x h
  rw [polar_line,← map_one D] at h
  have e := D.injective h
  have r : x ^ Nat.card V = 1 := pow_card_eq_one'
  rw [show Nat.card V = 3 by simp [V],pow_succ,pow_two,e,one_mul] at r
  exact r

def plane : quadraticForms G kˣ :=
  ⟨fun x => (lineForm D).val x.1,fun x => (lineForm D).property.1 x.1,
    fun x y z => (lineForm D).property.2 x.1 y.1 z.1⟩

abbrev radical := (bilinear (plane D)).ker

theorem radical_eq : radical D = (MonoidHom.fst V V).ker :=
  pull_radical (fun _ => rfl) (s := MonoidHom.inl V V) (fun _ => rfl) (nondegenerate D)

theorem tannakian (x : radical D) : (plane D).val x = 1 := by
  have t : x.val.1 = 1 := (radical_eq D ▸ x.property : x.val ∈ (MonoidHom.fst V V).ker)
  change (lineForm D).val x.val.1 = 1
  rw [t,q_one]

/-- The map (x,y) ↦ (1,x) descends to a nontrivial homomorphism. -/
theorem nontrivial_hom : Nontrivial ((G ⧸ radical D) →* radical D) := by
  let f := (MonoidHom.inr V V).comp (MonoidHom.fst V V)
  let d := f.codRestrict (radical D) (fun x => by rw [radical_eq]; rfl)
  have h : radical D ≤ d.ker := by
    intro x hx
    rw [radical_eq] at hx
    exact Subtype.ext (Prod.ext rfl (show x.1 = 1 from hx))
  let φ := QuotientGroup.lift _ d h
  obtain ⟨x,hx⟩ := exists_ne (1 : V)
  exact ⟨φ,1,fun e => hx (congrArg (fun y : radical D => y.val.2)
    (DFunLike.congr_fun e (QuotientGroup.mk (x,(1 : V)))))⟩

variable [IsAlgClosed k] [CharZero k]

theorem faithful : Function.Injective (cokernelAction (plane D)) :=
  cokernelAction_injective (p := MonoidHom.fst V V) (s := MonoidHom.inl V V)
    (fun _ => rfl) (fun _ => rfl) (nondegenerate D) (by exact ⟨1,by simp [V]⟩)

theorem no_isomorphism :
    ¬ Nonempty (((G ⧸ radical D) →* radical D) ≃* (cokernelAction (plane D)).ker) := by
  rintro ⟨e⟩
  obtain ⟨f,g,h⟩ := nontrivial_hom D
  exact h (e.injective (Subtype.ext (faithful D ((MonoidHom.mem_ker.mp (e f).property).trans
    (MonoidHom.mem_ker.mp (e g).property).symm))))

/-- A counterexample over every algebraically closed field of characteristic zero. -/
theorem counterexample (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ q : quadraticForms G kˣ, (∀ x : (bilinear q).ker, q.val x = 1) ∧
      ¬ Nonempty (((G ⧸ (bilinear q).ker) →* (bilinear q).ker) ≃* (cokernelAction q).ker) := by
  let D := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity V k).some.symm
  exact ⟨plane D,tannakian D,no_isomorphism D⟩

end CatLib.DavydovNikshych
