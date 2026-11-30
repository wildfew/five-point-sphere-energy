import FiniteCoverReplay

namespace FiniteCover

/-- Prefix encoding: 0--3 bisect one coordinate, L marks a core leaf, P an exterior leaf. -/
def walkWith (test : Box → Bool) (work : List Box) : List Char → Bool
  | [] => work.isEmpty
  | c::rs =>
    match work with
    | [] => false
    | b::bs =>
      if c == 'P' then test b && walkWith test bs rs
      else if c == 'L' then inside b coreBox && walkWith test bs rs
      else if '0'≤c && c≤'3' then
        let (l,r) := split b (c.toNat-'0'.toNat)
        walkWith test (l::r::bs) rs
      else false

abbrev walk := walkWith exterior
def verify (b : Box) (s : String) : Bool := walk [b] s.toList

/-- Computational certificate for a packed partition and its separately checked pieces. -/
inductive Cover (test : Box → Bool) : Box → Prop where
  | packed {b : Box} {s : String} (h : walkWith test [b] s.toList = true) : Cover test b
  | fork {b : Box} (i : Nat) (hi : i<4)
      (l : Cover test (split b i).1) (r : Cover test (split b i).2) : Cover test b

end FiniteCover

