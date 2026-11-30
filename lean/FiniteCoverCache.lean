import FiniteCoverArithmetic

namespace FiniteCover

inductive TrigTable where
  | empty
  | node (arg : Int) (s c : Iv) (left right : TrigTable)
deriving Inhabited

def TrigTable.lookup : TrigTable → Int → Iv × Iv
  | .empty, x => sincos x
  | .node k s c l r, x =>
    if x = k then (s,c) else if x < k then l.lookup x else r.lookup x

def TrigTable.checked : TrigTable → Bool
  | .empty => true
  | .node k s c l r => decide (sincos k=(s,c)) && l.checked && r.checked

theorem TrigTable.lookup_correct {t : TrigTable} (ht : t.checked = true) (x : Int) :
    t.lookup x = sincos x := by
  induction t with
  | empty => rfl
  | node k s c l r il ir =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ht
    rcases ht with ⟨⟨hk,hl⟩,hr⟩
    by_cases h : x=k
    · simp [lookup,h,hk]
    · by_cases h' : x<k
      · simp [lookup,h,h',il hl]
      · simp [lookup,h,h',ir hr]

end FiniteCover

