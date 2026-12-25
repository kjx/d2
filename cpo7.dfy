 include "reccy6.dfy"

//verifies - xmas eve 25Dec2026 - time nnightly verify $VV  cpo7.dfy --progress=batch  --verification-time-limit=30 ; date;  say "done"

lemma {:timeLimit 30} CLONING_PRESERVES_OWNERSHIP(k : Object, v : Object, l : Object, w : Object, m : Klon)
 decreases k.AMFO

requires clonePreconds(k,v,l,w,m)
//   requires k.Ready()
//   requires v.Ready()
//   requires klonCalid(m)
//   requires m.objectInKlon(k)
//   requires v == m.m[k]
//   requires klonLine(k,v,m)
//
//   requires l.Ready()
//   requires w.Ready()
//   requires klonCalid(m)
//   requires m.objectInKlon(l)
//   requires w == m.m[l]
//   requires klonLine(l,w,m)

requires inside(k,l)
 ensures (v.AMFO >= k.AMFB)  //grrrr…
 ensures (w.AMFO >= l.AMFB)
// ensures inside(v,w)

 ensures || (outside(l,m.o))
         || (inside(v,w))
  {
    assert inside(k,l);

    if (outside(k,m.o) && outside(l,m.o))
      {
        CLONE_OUTSIDE1(k,v,l,w,m);
        assert inside(v,w);
        return;
      }

    if ((k == m.o) && (outside(l,m.o)))
      {
        CLONE_PIVOUT2(k,v,l,w,m);
        assert (v == m.c);
        // assert inside(v,w);
        assert outside(w,m.c);
        return;
      }

    if (strictlyInside(k,m.o) && outside(l,m.o))
      {
        CLONE_INOUT3(k,v,l,w,m);
        assert strictlyInside(v,m.c);
        assert outside(w,m.c);
        return;
      }

    if (k == l)
      {
        CLONE_EQ4(k,v,l,w,m);
        assert v == w;
        assert inside(v,w);
        return;
      }

    if (inside(l,m.o))
      {
        CLONING_II456(k,v,l,w,m);
        assert inside(v,w);
        assert inside(w,m.c);
        return;
      }

  // if (cccc)
  //     {
  //       cccc(k,v,l,w,m);
  //       assert cccccc;
  //       assert cccccc;
  //       assert cccccc;
  //       assert cccccc;
  //       assert cccccc;
  //       return;
  //     }


 assert {:contradiction} false by {
assert not(outside(k,m.o) && outside(l,m.o));
assert not((k == m.o) && (outside(l,m.o)));
assert not((k == m.o) && outside(k,m.o));

      assert not(pivotlyOutside(k,m.o)) ;
      assert not (outside(l,m.o));

      assert not( (strictlyInside(k,m.o) && outside(l,m.o)));
      assert not(k == l);
      assert not(inside(l,m.o));

      assert not(outside(l,m.o)) && not(inside(l,m.o));
      assert inside(l,m.o) && not(inside(l,m.o));
     }
  }




lemma EEJIT(aa : Owner, bb : Owner)
 requires AllReady(aa + bb)
 requires flatten(aa) >= flatten(bb)
  ensures forall b <- flatten(bb) :: exists a <- aa :: inside(a,b)
  {}










lemma CPO_COVERAGE(k : Object, v : Object, l : Object, w : Object, m : Klon)
 decreases k.AMFO

requires clonePreconds(k,v,l,w,m)

requires inside(k,l)
//  ensures (v.AMFO >= k.AMFB)  //grrrr…
//  ensures (w.AMFO >= l.AMFB)
// // ensures inside(v,w)
//
//  ensures || (outside(l,m.o))
//          || (inside(v,w))
  {
    assert inside(k,l);

    if (outside(k,m.o) && outside(l,m.o))
      {
        //CLONE_OUTSIDE1(k,v,l,w,m);
        assume inside(v,w);
        return;
      }

// assert not(outside(k,m.o) && outside(l,m.o));

    if ((k == m.o) && (outside(l,m.o)))
      {
        //CLONE_PIVOUT2(k,v,l,w,m);
        assume (v == m.c);
        // assume inside(v,w);
        assume outside(w,m.c);
        return;
      }
//
//
// assert not(outside(k,m.o) && outside(l,m.o));
// assert not((k == m.o) && (outside(l,m.o)));

    if (strictlyInside(k,m.o) && outside(l,m.o))
      {
        //CLONE_INOUT3(k,v,l,w,m);
        assume strictlyInside(v,m.c);
        assume outside(w,m.c);
        return;
      }

// assert not(outside(k,m.o) && outside(l,m.o));
// assert not((k == m.o) && (outside(l,m.o)));
// assert not( (strictlyInside(k,m.o) && outside(l,m.o)));

    if (k == l)
      {
        //CLONE_EQ4(k,v,l,w,m);
        assume v == w;
        assume inside(v,w);
        return;
      }
//
// assert not(outside(k,m.o) && outside(l,m.o));
// assert not((k == m.o) && (outside(l,m.o)));
// assert not( (strictlyInside(k,m.o) && outside(l,m.o)));
// assert not(k == l);

    if (inside(l,m.o))
      {
        //CLONING_II456(k,v,l,w,m);
        assume inside(v,w);
        assume inside(w,m.c);
        return;
      }

 assert {:contradiction} false by {
      assert not(pivotlyOutside(k,m.o)) ;
      assert not (outside(l,m.o));

      assert not( (strictlyInside(k,m.o) && outside(l,m.o)));
      assert not(k == l);
      assert not(inside(l,m.o));

      assert not(outside(l,m.o)) && not(inside(l,m.o));
      assert inside(l,m.o) && not(inside(l,m.o));
     }
  }
