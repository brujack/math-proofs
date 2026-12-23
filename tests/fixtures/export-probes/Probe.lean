/-!
The solution side of the export-checker fixture (core only). Each declaration puts one
shape into the export: a mutual and a nested inductive, a structure, `Quot`, natural and
string literals (one needing every kind of JSON escape), `let`, a projection, `mdata`, universe
parameters, and mutual `def`, `theorem` and `partial def` pairs of which the theorems use
one member only, so the sibling is named in `all` and has no record.
-/

namespace Probe

mutual
inductive Ev : Nat → Prop where
  | zero : Ev 0
  | succ : ∀ n, Od n → Ev (n + 1)
inductive Od : Nat → Prop where
  | succ : ∀ n, Ev n → Od (n + 1)
end

inductive Tree where
  | node (children : List Tree)

structure S where
  val : Nat
  h : val > 0

def zeroClass : Quot (fun a b : Nat => a = b) := Quot.mk _ 0

def classValue : Nat := Quot.lift (fun n => n) (fun _ _ same => same) zeroClass

def big : Nat := 123456789012345678901234567890

def greeting : String := "hello, \"probe\"\n"

def escapes : String := "\x0c\x08\x01\t\r\n\"\\/😀"

-- `no_index` leaves an `mdata` node in the .olean term, which the export drops.
def annotated : Nat := no_index (7 : Nat)

def doubled (s : S) : Nat :=
  let x := s.val
  x + x

def ident.{u} {α : Sort u} (a : α) : α := a

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

mutual
theorem addZeroLeft : ∀ n : Nat, n + 0 = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (addZeroRight n)
theorem addZeroRight : ∀ n : Nat, n + 0 = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (addZeroLeft n)
end

mutual
partial def ping (n : Nat) : Nat := if n = 0 then 0 else pong (n - 1)
partial def pong (n : Nat) : Nat := ping n
end

-- No theorem mentions it: a target that is not pinned.
def lonely : Nat := 1

theorem ev_zero : Ev 0 := .zero

theorem leaf_eq : Tree.node [] = Tree.node [] := rfl

theorem doubled_pos (s : S) : doubled s > 0 := Nat.add_pos_left s.h _

theorem classValue_eq : classValue = 0 := rfl

theorem big_eq : big = 123456789012345678901234567890 := rfl

theorem greeting_eq : greeting = "hello, \"probe\"\n" := rfl

theorem escapes_eq : escapes = "\x0c\x08\x01\t\r\n\"\\/😀" := rfl

theorem annotated_eq : annotated = 7 := rfl

theorem ident_eq : ident (3 : Nat) = 3 := rfl

theorem isEven_zero : isEven 0 = true := rfl

theorem three_add_zero : 3 + 0 = 3 := addZeroLeft 3

theorem ping_eq : ping 1 = ping 1 := rfl

end Probe
