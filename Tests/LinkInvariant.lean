import CatLib.TQFT.LinkScalar

/-! # Closed coupon-free diagrams, with and without the scalar identification -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT RibbonDiagram LinkDiagram
open CatLib.FusionCenter

section Ribbon
variable {ι : Type*} {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] (F : ι → C) (r : RibbonStructure C) (X Y : Word ι)

example (A B : LinkDiagram ι) :
    value F r (split A B) = value F r A * value F r B := value_split F r A B

example (f : RibbonDiagram (NoCoupons ι) X Y) (g : RibbonDiagram (NoCoupons ι) Y X) :
    value F r (closure (f.seq g)) = value F r (closure (g.seq f)) := value_cyclic F r f g

example (i : ι) :
    value F r (closure (curlPos (.of (.up i)))) = value F r (unknot i 1) := by
  rw [value_closure, value_unknot, eval_curlPos]
  rfl

example (i : ι) :
    value F r (closure (curlNeg (.of (.down i)))) = value F r (unknot i (-1)) := by
  rw [value_closure, value_unknot, eval_curlNeg]
  exact r.framedUnknot_dual (F i) (-1)

end Ribbon

section Scalar
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (r : RibbonStructure C) (i j : SimpleClass C)
local notation "F" => (fun a : SimpleClass C => SimpleClass.rep a)

example (m : ℤ) :
    scalar k F r (unknot i m) = twistScalar k r i ^ m * ribbonSimpleDimensionOver k r i :=
  scalar_unknot k r i m

example : scalar k F r (hopf (.of (.up i)) (.of (.up j))) = r.sMatrix k i j :=
  scalar_hopf k r i j

example : scalar k F r (hopf (.of (.down i)) (.of (.up j))) = hopfLinkMatrix k r i j :=
  scalar_hopf_reversed k r i j
end Scalar

#print axioms value_empty
#print axioms value_split
#print axioms value_closure
#print axioms value_cyclic
#print axioms value_changeCut
#print axioms value_mate
#print axioms value_reverse
#print axioms value_unknot
#print axioms value_hopf
#print axioms scalar_empty
#print axioms scalar_split
#print axioms scalar_loop
#print axioms scalar_unknot
#print axioms scalar_hopf
#print axioms scalar_hopf_reversed
#print axioms scalar_framedMeridian
