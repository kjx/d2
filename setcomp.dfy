class Object {
    predicate Ready() {true}
}

type Owner = set<Object>


opaque function collectObjectOutsideAvoiding(o : Object, pivot : Object) : (rv : set<Object>)

opaque function Unknown(n : nat) : nat {n}

opaque predicate outside(part : Object, whole : Object) reads {}

opaque function argh(o : Object) : Owner reads {}

opaque function ownerz(o : Object) : Owner reads {}

function allAMFOs(soup : Owner) : Owner reads {}

lemma {:axiom} allAMFOsDecreases(s1 : Owner, s0 : Owner)
 //s1 >= s0 ==>   allAMFOs(s1) decreases to  allAMFOs(s0)
  requires s1 > s0
   ensures allAMFOs(s1) >= allAMFOs(s1)
   ensures allAMFOs(s1) decreases to allAMFOs(s1)



lemma Comprehension(ss : map<nat,nat>, tt : set<nat>)
  requires forall s <- ss.Keys :: Unknown(s) == ss[s]
   ensures (set s <- ss :: Unknown(s)) == (set s <- ss :: ss[s])
   {}

datatype Klon = Klon(m : map<Object,Object>, o : Object, c : Object)
{
    predicate Calid() {true}
    predicate allInKlon(soup : Owner) {soup <= m.Keys}
}




lemma MULDOON001(soup : Owner, m : Klon)
 //recursive version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
//decreases soup  (betterx` for recursion)
  decreases allAMFOs(soup), 2, 10
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.allInKlon(soup)
   requires soup <= m.m.Keys

   requires forall o <- soup ::
        collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)
    ensures (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo)
{
  if (soup == {}) {
      assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
     return; }

  assert soup > {};
     var o :| (o in soup);
     assert collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c);

  var sone := soup - {o};

allAMFOsDecreases(soup,sone);
MULDOON001(sone, m);

  assert  (set o <- sone, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
            ==
            (set o <- sone, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);

  assert soup == sone + {o};

  assert  (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
}




lemma MULDOON001_OLD(soup : Owner, pivot : Object, m : Klon)
 //recursive version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
//decreases soup  (better for recursion)
  decreases allAMFOs(soup), 2, 10
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.o == pivot
   requires m.allInKlon(soup)
   requires soup <= m.m.Keys

   requires forall o <- soup ::
        collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)
    ensures (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo)
{
  if (soup == {}) {
      assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
     return; }

  assert soup > {};
     var o :| (o in soup);
     assert collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c);

  var sone := soup - {o};


allAMFOsDecreases(soup,sone);
MULDOON001_OLD(sone, pivot, m);

  assert  (set o <- sone, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
            ==
            (set o <- sone, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);

  assert soup == sone + {o};

  assert  (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
}














function cOOA(o : Object, pivot : Object) : (rv : set<Object>)
  decreases allAMFOs({o}), 1
    //  reads {}
    { // collectObjectOutsideAvoiding(o, pivot)  }
      assume o.Ready();
      if (outside(o,pivot)) then (argh(o))
        else if (o == pivot) then ({})
          else (cOA(ownerz(o),pivot)) }


function cOA(soup : Owner, pivot : Object) : (rv : set<Object>)
///gets all outside owners - avoiding the pivot and any owners reachable ONLY through that.
   decreases allAMFOs(soup), 2
   requires forall o <- soup :: o.Ready()
//KJX    ensures forall seed <- soup, r <- seed.AMFO :: fromPartToWholeWithoutTheTroll(seed,r,pivot)
    { (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,pivot) :: ooo) }


lemma MULDOON000(soup : Owner, m : Klon)
 //recursive version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
//decreases soup  (betterx` for recursion)
  decreases soup
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.allInKlon(soup)
   requires soup <= m.m.Keys

   requires forall o <- soup ::
        cOOA(o,m.o) == cOOA(m.m[o],m.c)
    ensures (set o <- soup, ooo <- cOOA(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- cOOA(m.m[o],m.c) :: ooo)
{
  if (soup == {}) {
      assert (set o <- soup, ooo <- cOOA(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- cOOA(m.m[o],m.c) :: ooo);
     return; }

  assert soup > {};
    //  var o :| (o in soup) && (allAMFOs(soup) decreases to allAMFOs((soup - {o})));
     var o :| (o in soup);
     assert cOOA(o,m.o) == cOOA(m.m[o],m.c);

     var sone := soup - {o};
    assert o in soup;

  assert (soup decreases to (soup - {o}));

MULDOON000(sone, m);

  assert  (set o <- sone, ooo <- cOOA(o,m.o) :: ooo)
            ==
            (set o <- sone, ooo <- cOOA(m.m[o],m.c) :: ooo);

  assert soup == sone + {o};

  assert  (set o <- soup, ooo <- cOOA(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- cOOA(m.m[o],m.c) :: ooo);
}






lemma MULDOON999(soup : Owner, m : Klon, closure : (Object,Object) -> Owner)
 //recursive version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
//decreases soup  (betterx` for recursion)
  decreases soup
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.allInKlon(soup)
   requires soup <= m.m.Keys

   requires forall o <- soup ::
        closure(o,m.o) == closure(m.m[o],m.c)
    ensures (set o <- soup, ooo <- closure(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- closure(m.m[o],m.c) :: ooo)
{
  if (soup == {}) {
      assert (set o <- soup, ooo <- closure(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- closure(m.m[o],m.c) :: ooo);
     return; }

  assert soup > {};
    //  var o :| (o in soup) && (allAMFOs(soup) decreases to allAMFOs((soup - {o})));
     var o :| (o in soup);
     assert closure(o,m.o) == closure(m.m[o],m.c);

     var sone := soup - {o};

    SetPlusMinus1(soup,sone,o);
    assert forall x :: ((x in soup) && (x !in sone)) ==> (x == o);

     assert o in soup;
     assert o !in sone;

     assert (soup decreases to (soup - {o}));

     MULDOON999(sone, m, closure);


  assert  (set x <- sone, ooo <- closure(x,m.o) :: ooo)
            ==
            (set x <- sone, ooo <- closure(m.m[x],m.c) :: ooo);
//
//   assert  (set x <- sone + {o}, ooo <- closure(x,m.o) :: ooo)
//             ==
//             (set x <- sone + {o}, ooo <- closure(m.m[x],m.c) :: ooo);

  assert soup == sone + {o};


forall x <- soup ensures ((set x <- soup, ooo <- closure(x,m.o) :: ooo)
                        ==
                          (set x <- soup, ooo <- closure(m.m[x],m.c) :: ooo))
    {
      if (x in sone)
        {
          assert closure(x,m.o) == closure(m.m[x],m.c);
        } else {
          assert (x !in sone) && (x in soup);
          assert closure(o,m.o) == closure(m.m[o],m.c);
          assert forall x :: ((x in soup) && (x !in sone)) ==> (x == o);
          assert x == o;
        }
    }


  assert  (set x <- soup, ooo <- closure(x,m.o) :: ooo)
            ==
            (set x <- soup, ooo <- closure(m.m[x],m.c) :: ooo);
}



lemma orig_MULDOON999(soup : Owner, m : Klon, closure : (Object,Object) -> Owner)
 //recursive version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
//decreases soup  (betterx` for recursion)
  decreases soup
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.allInKlon(soup)
   requires soup <= m.m.Keys

   requires forall o <- soup ::
        closure(o,m.o) == closure(m.m[o],m.c)
    ensures (set o <- soup, ooo <- closure(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- closure(m.m[o],m.c) :: ooo)
{
  if (soup == {}) {
      assert (set o <- soup, ooo <- closure(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- closure(m.m[o],m.c) :: ooo);
     return; }

  assert soup > {};
    //  var o :| (o in soup) && (allAMFOs(soup) decreases to allAMFOs((soup - {o})));
     var o :| (o in soup);
     assert closure(o,m.o) == closure(m.m[o],m.c);

     var sone := soup - {o};
    assert o in soup;

  assert (soup decreases to (soup - {o}));

MULDOON999(sone, m, closure);

  assert  (set o <- sone, ooo <- closure(o,m.o) :: ooo)
            ==
            (set o <- sone, ooo <- closure(m.m[o],m.c) :: ooo);

  assert soup == sone + {o};

  assert  (set o <- soup, ooo <- closure(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- closure(m.m[o],m.c) :: ooo);
}




lemma SetPlusMinus1<T>(whole : set<T>, most : set<T>, extra : T)
// whole == most + exxtra
 requires extra in whole
 requires whole - {extra} == most
  ensures most + {extra} == whole
  ensures forall x :: ((x in whole) && (x !in most)) ==> (x == extra)
{}







lemma MULDOON888(soup : Owner, m : Klon)
 //recursive version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
//decreases soup  (betterx` for recursion)
  decreases soup
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.allInKlon(soup)
   requires soup <= m.m.Keys

   requires forall o <- soup ::
        cOOA(o,m.o) == cOOA(m.m[o],m.c)
    ensures (set o <- soup, ooo <- cOOA(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- cOOA(m.m[o],m.c) :: ooo)
{

     assert forall o <- soup :: cOOA(o,m.o) == cOOA(m.m[o],m.c);
     var xfun : (Object,Object) -> Owner := cOOA;
     assert forall o <- soup :: xfun(o,m.o) == xfun(m.m[o],m.c);


    MULDOON999(soup,m,cOOA)  by
    {
           assert forall o <- soup :: cOOA(o,m.o) == cOOA(m.m[o],m.c);

    }
}

























lemma MULDOON998(soup : Owner, m : Klon, closure : (Object,Object) -> Owner)
 //recursive version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
//decreases soup  (betterx` for recursion)
  decreases soup
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.allInKlon(soup)
   requires soup <= m.m.Keys

   requires forall o <- soup ::
        closure(o,m.o) == closure(m.m[o],m.c)
    ensures (set o <- soup, ooo <- closure(o,m.o) :: ooo)
            ==
            (set o <- soup, ooo <- closure(m.m[o],m.c) :: ooo)
{


forall x <- soup ensures ((set x <- soup, ooo <- closure(x,m.o) :: ooo)
                        ==
                          (set x <- soup, ooo <- closure(m.m[x],m.c) :: ooo))
    {
      assert closure(x,m.o) == closure(m.m[x],m.c);
    }


  assert  (set x <- soup, ooo <- closure(x,m.o) :: ooo)
            ==
            (set x <- soup, ooo <- closure(m.m[x],m.c) :: ooo);
}
