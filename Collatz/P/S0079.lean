import Collatz.S.S0079
import Collatz.P.S0081
import Collatz.P.S0080
import Collatz.P.S0035

theorem Collatz.P.S0079 : Collatz.S.S0079 :=
  Collatz.P.S0081 (Collatz.P.S0080 Collatz.P.S0035)
