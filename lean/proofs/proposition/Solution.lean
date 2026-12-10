-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Lattices.Tamari.GarberQuestion62

open scoped BinaryTree
open D5.S3.Combinatorics.Lattices.Tamari

private theorem garberTamariLE_iff {m : ℕ} (a b : GarberTrees m) :
    garberTamariLE a b ↔ RotationReach a.val b.val := by
  constructor
  · intro h
    refine h RotationReach (fun _ => .refl) (fun {_ _ _} h₁ h₂ => h₁.trans h₂)
      (fun x y z => Relation.ReflTransGen.single (.root x y z)) ?_ ?_
    · intro x y t hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (.left t hstep)
    · intro t x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (.right t hstep)
  · intro h r hrefl htrans hroot hleft hright
    have step {x y : FullTree} (hxy : RightRotation x y) : r x y := by
      induction hxy with
      | root x y z => exact hroot x y z
      | left t _ ih => exact hleft t ih
      | right t _ ih => exact hright t ih
    have reach {x y : FullTree} (hxy : RotationReach x y) : r x y := by
      induction hxy with
      | refl => exact hrefl _
      | tail _ hstep ih => exact htrans ih (step hstep)
    exact reach h

private theorem garberBooleanFamily_iff {α : Type*} [CompleteLattice α] (C : Set α) :
    garberIsBooleanFamily (fun x y : α => x ≤ y) C ↔ IsBooleanFamily C := by
  change (IsAntichain (· ≤ ·) C ∧ (∀ x ∈ C, ¬ IsTop x) ∧
    ∀ S T : Set α, S ⊆ C → T ⊆ C →
      ∃ a b c : α,
        IsGLB S a ∧ IsGLB T b ∧ IsGLB (S ∩ T) c ∧ IsLUB ({a, b} : Set α) c) ↔
    IsBooleanFamily C
  constructor
  · rintro ⟨hanti, htop, hidentity⟩
    refine ⟨hanti, fun hx => htop ⊤ hx (fun _ => le_top), ?_⟩
    intro S T hS hT
    obtain ⟨a, b, c, ha, hb, hc, hj⟩ := hidentity S T hS hT
    have ea : a = sInf S := ha.unique (isGLB_sInf S)
    have eb : b = sInf T := hb.unique (isGLB_sInf T)
    have ec : c = sInf (S ∩ T) := hc.unique (isGLB_sInf _)
    calc
      sInf S ⊔ sInf T = a ⊔ b := by rw [ea, eb]
      _ = c := (isLUB_pair (a := a) (b := b)).unique hj
      _ = sInf (S ∩ T) := ec
  · rintro ⟨hanti, htop, hidentity⟩
    refine ⟨hanti, ?_, ?_⟩
    · intro x hx h
      exact htop ((le_antisymm le_top (h ⊤) : x = ⊤) ▸ hx)
    · intro S T hS hT
      refine ⟨sInf S, sInf T, sInf (S ∩ T), isGLB_sInf _, isGLB_sInf _, isGLB_sInf _, ?_⟩
      rw [← hidentity S T hS hT]
      exact isLUB_pair

private theorem garberBooleanAtRank_iff {n : ℕ} (C : Set (GarberTrees (n + 1))) :
    garberIsBooleanFamily garberTamariLE C ↔ IsBooleanFamily C := by
  have hrel : (@garberTamariLE (n + 1)) = (fun x y : Trees (n + 1) => x ≤ y) :=
    funext fun x => funext fun y => propext (garberTamariLE_iff x y)
  rw [hrel]
  exact garberBooleanFamily_iff C

private def garberFamilyEquiv (n : ℕ) :
    GarberMaximumFamilies n ≃ MaximumFamilies (Trees (n + 1)) n where
  toFun A := ⟨A.val, (garberBooleanAtRank_iff A.val).mp A.property.1, A.property.2⟩
  invFun A := ⟨A.carrier, (garberBooleanAtRank_iff A.carrier).mpr A.boolean, A.card⟩
  left_inv A := Subtype.ext rfl
  right_inv A := by cases A; rfl

private theorem garberFamilyLE_iff (n : ℕ) (A B : GarberMaximumFamilies n) :
    garberFamilyLE A B ↔ garberFamilyEquiv n A ≤ garberFamilyEquiv n B := by
  change (∀ x ∈ A.val, ∃ y ∈ B.val, garberTamariLE x y) ↔
    lowerClosure A.val ≤ lowerClosure B.val
  rw [lowerClosure_le]
  constructor
  · intro h x hx
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact mem_lowerClosure.mpr ⟨y, hy, (garberTamariLE_iff x y).mp hxy⟩
  · intro h x hx
    obtain ⟨y, hy, hxy⟩ := mem_lowerClosure.mp (h hx)
    exact ⟨y, hy, (garberTamariLE_iff x y).mpr hxy⟩

private theorem garberHasOrderIso_iff
    {α β γ δ : Type*} [LE α] [LE β] {r : γ → γ → Prop} {s : δ → δ → Prop}
    (e : γ ≃ α) (f : δ ≃ β)
    (he : ∀ x y, r x y ↔ e x ≤ e y) (hf : ∀ x y, s x y ↔ f x ≤ f y) :
    garberHasOrderIso r s ↔ Nonempty (α ≃o β) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨{ toEquiv := (e.symm.trans g).trans f, map_rel_iff' := ?_ }⟩
    intro a b
    change f (g (e.symm a)) ≤ f (g (e.symm b)) ↔ a ≤ b
    refine (hf _ _).symm.trans ((hg _ _).trans ?_)
    simpa only [Equiv.apply_symm_apply] using he (e.symm a) (e.symm b)
  · rintro ⟨g⟩
    refine ⟨(e.trans g.toEquiv).trans f.symm, ?_⟩
    intro x y
    change s (f.symm (g (e x))) (f.symm (g (e y))) ↔ r x y
    refine (hf _ _).trans ?_
    simpa only [Equiv.apply_symm_apply, g.le_iff_le] using (he x y).symm

private def garberDyckEquiv (n : ℕ) : GarberDyckPaths n ≃ DyckPaths n where
  toFun p := ⟨p.val, p.property⟩
  invFun p := ⟨p.val, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def garberTamariDyckEquiv (n : ℕ) :
    GarberDyckPaths n ≃ TamariDyckPaths n where
  toFun p := ⟨garberDyckEquiv n p⟩
  invFun p := (garberDyckEquiv n).symm p.path
  left_inv _ := rfl
  right_inv _ := rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  obtain ⟨hcard, htree, hpartition, hheight, hdyck⟩ :=
    D5.S3.Combinatorics.Lattices.Tamari.result n hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [garberBooleanAtRank_iff] using hcard
  · exact (garberHasOrderIso_iff (s := @garberTamariLE n)
      (garberFamilyEquiv n) (Equiv.refl (Trees n))
      (garberFamilyLE_iff n) (fun x y => garberTamariLE_iff x y)).mpr htree
  · exact (garberHasOrderIso_iff
      (s := fun P Q : GarberNoncrossingPartitions n => P.val ≤ Q.val)
      (garberFamilyEquiv n) (Equiv.refl (NoncrossingPartitions n)) (garberFamilyLE_iff n)
      (fun _ _ => Iff.rfl)).trans hpartition
  · exact (garberHasOrderIso_iff (s := @garberDyckHeightLE n)
      (garberFamilyEquiv n) (garberDyckEquiv n)
      (garberFamilyLE_iff n) (fun _ _ => Iff.rfl)).trans hheight
  · exact (garberHasOrderIso_iff (s := @garberDyckTamariLE n)
      (garberFamilyEquiv n) (garberTamariDyckEquiv n)
      (garberFamilyLE_iff n)
      (fun x y => garberTamariLE_iff (garberDyckTree x) (garberDyckTree y))).mpr hdyck
