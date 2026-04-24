module fifo( 
  input clock, rd, wr,
  output full, empty,
  input [7:0] data_in,
  output reg [7:0] data_out,
  input rst);
  
  reg [7:0] mem [31:0];
  reg [4:0] wr_ptr;
  reg [4:0] rd_ptr; 

  always@(posedge clock)
  begin
    if (rst == 1'b1)
      begin
        data_out <= 0;
        rd_ptr <= 0;
        wr_ptr <= 0;
        for(int i = 0; i < 32; i++) begin
          mem[i] <= 0;
        end
      end
    else
      begin
        if ((wr == 1'b1) && (full == 1'b0))
          begin
            mem[wr_ptr] <= data_in;
            wr_ptr = wr_ptr + 1;
          end
        
        if((rd == 1'b1) && (empty == 1'b0))
          begin
            data_out <= mem[rd_ptr];
            rd_ptr <= rd_ptr + 1;
          end
      end
  end
  
  assign empty = ((wr_ptr - rd_ptr) == 0) ? 1'b1 : 1'b0; 
  assign full  = ((wr_ptr - rd_ptr) == 31) ? 1'b1 : 1'b0; 

  // -------------------------------------------------------
  // FORMAL VERIFICATION PROPERTIES
  // -------------------------------------------------------
  `ifdef FORMAL

    // Track whether we've seen at least one clock edge
    reg f_past_valid;
    initial f_past_valid = 0;
    always @(posedge clock) f_past_valid <= 1;

    // ---- Reset behaviour ----
    // After reset, pointers must be zero
    always @(posedge clock) begin
      if (f_past_valid && $past(rst))
        begin
          assert(wr_ptr == 0);
          assert(rd_ptr == 0);
          assert(empty  == 1'b1);
          assert(full   == 1'b0);
        end
    end

    // ---- Pointer constraints ----
    // Write pointer must never exceed read pointer by more than 31
    always @(posedge clock)
      assert((wr_ptr - rd_ptr) <= 31);

    // Pointers are 5-bit so they naturally wrap — assert they stay in range
    always @(posedge clock) begin
      assert(wr_ptr <= 31);
      assert(rd_ptr <= 31);
    end

    // ---- Full / Empty flags are mutually exclusive ----
    always @(posedge clock)
      assert(!(full && empty));

    // ---- FIFO full flag correctness ----
    always @(posedge clock)
      assert(full == ((wr_ptr - rd_ptr) == 31));

    // ---- FIFO empty flag correctness ----
    always @(posedge clock)
      assert(empty == (wr_ptr == rd_ptr));

    // ---- No write when full ----
    // If full, write pointer must not advance
    always @(posedge clock) begin
      if (f_past_valid && !$past(rst) && $past(full))
        assert(wr_ptr == $past(wr_ptr));
    end

    // ---- No read when empty ----
    // If empty, read pointer must not advance
    always @(posedge clock) begin
      if (f_past_valid && !$past(rst) && $past(empty))
        assert(rd_ptr == $past(rd_ptr));
    end

    // ---- Write pointer advances on valid write ----
    always @(posedge clock) begin
      if (f_past_valid && !$past(rst) && $past(wr) && !$past(full))
        assert(wr_ptr == ($past(wr_ptr) + 1));
    end

    // ---- Read pointer advances on valid read ----
    always @(posedge clock) begin
      if (f_past_valid && !$past(rst) && $past(rd) && !$past(empty))
        assert(rd_ptr == ($past(rd_ptr) + 1));
    end

    // ---- Cover points (reachability) ----
    always @(posedge clock) begin
      cover(full);            // FIFO can become full
      cover(empty);           // FIFO can become empty
      cover(rd && !empty);    // A valid read can occur
      cover(wr && !full);     // A valid write can occur
    end

    // ---- Assume reset at time zero ----
    initial assume(rst);

  `endif

endmodule